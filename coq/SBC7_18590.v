(* SBC7_18590.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18590) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18590_00 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RE_0LA1LG_1RF0LB_0RD---_0RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18590_01 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RE_0LA1LG_1RF0LB_0RD0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18590_02 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RE_0LA1RG_1RF0LB_0RD---_0LG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [1] [0;0;1] [1] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18590_03 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RE_0LA1RG_1RF0LB_0RD---_0LG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [1] [0;0;1] [1] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18590_04 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RE_0LA1RG_1RF0LB_0RD0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [1] [0;0;1] [1] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18590_05 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RE_0LA1RG_1RF0LB_0RD0RF_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [1] [0;0;1] [1] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18590_06 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RE_0RE0RG_1RA1LF_0LA0LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18590_07 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RE_1RB0LA_1RF0LB_0RG---_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18590_08 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RE_1RB0LA_1RF0LB_0RG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18590_09 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RE_1RB0LA_1RF0LB_0RG---_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18590_10 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RE_1RB0LA_1RF0LB_0RG---_0LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18590_11 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RF_0LA0RB_1RC0RD_0RD0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18590_12 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RF_0LA0RB_1RC1LD_0RD0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18590_13 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RF_0LA0RB_1RC1LD_0RD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18590_14 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RF_0LA0RB_1RC1LG_0RD1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
