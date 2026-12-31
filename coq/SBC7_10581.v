(* SBC7_10581.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10581) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10581_00 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD0LA_1LB0RF_0LG1LD_0RB0LD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10581_01 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD0LA_1LB0RF_0LG1LD_0RB0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10581_02 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD0LA_1LB0RF_1LB1LD_0RG0LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10581_03 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD0LA_1LB0RF_1LB1LD_0RG0LE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10581_04 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD0LA_1LB0RF_1LG1LD_0RB0LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10581_05 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD0LA_1LB0RF_1LG1LD_0RG0LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10581_06 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD0RC_1LB0RF_1LB0LE_1RG---_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10581_07 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD0RC_1LE0RF_1LB0LE_1RG---_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_10581_08 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD0RG_1LE0LF_1RA1RF_0LA1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10581_09 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD1RF_0LB---_0LA1LE_0LB0RG_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 1%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_10581_10 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD1RG_1RE0LF_1LF1RA_0LB1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A B (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=101110 d1a=- *)
Lemma sbc7_10581_11 : ~halts (TM_from_str "1RB1RA_1RC0LF_0LC0RD_1RE---_1LF0RF_0RA0LG_1LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [1;0;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;1;0] [1;0;0;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10581_12 : ~halts (TM_from_str "1RB1RA_1RC0LF_0LD1RE_0LA1LD_0RF0RB_0RG1LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10581_13 : ~halts (TM_from_str "1RB1RA_1RC0LF_1LD0RA_1LE0LD_0LF1LF_0RG0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RF_1RD0LA_1RE0RD_0RF1RF_0LG0RC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10581_14 : ~halts (TM_from_str "1RB1RA_1RC0LF_1LD0RA_1LE0LD_0LF1LF_1LG0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RF_1RD0LA_1RE0RD_0RF1RF_1RG0RC_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.
