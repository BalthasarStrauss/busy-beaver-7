(* SBC7_14069.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14069) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_14069_00 : ~halts (TM_from_str "1RB0LE_1RC0RC_0LD1RG_1LF1LE_1LA0LD_0RC0RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LC_0RD1LG_1RF1RE_1RA0RD_0LC0LB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_14069_01 : ~halts (TM_from_str "1RB0LE_1RC0RC_0RD1RB_1RE1RA_1RF1LG_0LE---_0LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_14069_02 : ~halts (TM_from_str "1RB0LE_1RC0RC_0RD1RB_1RE1RA_1RF1LG_1LD---_0LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14069_03 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD0RA_0RF0LA_1LD0RG_1LG1RC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14069_04 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD0RE_0LA1RB_0RF0LC_0RG---_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;0;1] [0] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14069_05 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD0RE_0LA1RB_1LF0LC_0RG---_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;0;1] [0] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_14069_06 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD1RF_---0LA_1RA1LG_0LE0RF_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LC_1RD1LF_---0RA_1LA1RG_0RE0LF_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [1] [0] [1;0;0;0] [1;0;0;1] [1;1;1;1] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14069_07 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD1RG_1RC1RE_1LA1RF_0LD---_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14069_08 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD1RG_1RC1RE_1LA1RF_1LA---_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14069_09 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD---_1LA0RF_0LA1RD_0RG0RE_0LD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14069_10 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD---_1LA0RF_0LA1RD_0RG0RE_0LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14069_11 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD---_1LA0RF_0LA1RD_0RG0RE_1LF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14069_12 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD0LE_1LA0RF_0LA1RD_1LA0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14069_13 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD0LE_1LA0RF_0LA1RF_1LA0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14069_14 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD0LE_1LA0RF_0LA1RF_1LA1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
