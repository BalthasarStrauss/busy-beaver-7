(* SBC7_18519.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18519) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18519_00 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RE_1RA0RG_1RD1LF_1RC0LG_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18519_01 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RE_1RC1LG_1RF0LC_1RC0RB_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18519_02 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RE_1RE0LD_0RG0LF_1RA1RC_1LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18519_03 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RA_0LA1LF_0LF0LB_1RF0RG_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18519_04 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA0RA_1RF0LG_0RD---_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18519_05 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA0RA_1RF0LG_0RD---_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18519_06 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA0RF_1RF0LG_0RD---_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18519_07 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA0RF_1RF0LG_0RD---_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18519_08 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA0RF_1RF0LG_0RD0LB_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18519_09 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA0RF_1RF0LG_0RD1LD_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18519_10 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA0RF_1RF0RG_0RD0LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18519_11 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA0RF_1RF1LD_0RD1LG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18519_12 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA0RG_1RF1LD_0RD0LE_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18519_13 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA1RA_1RF1LD_0RG0RC_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18519_14 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA1RF_1RF1LD_0RG0LE_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
