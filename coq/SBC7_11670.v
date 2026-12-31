(* SBC7_11670.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11670) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11670_00 : ~halts (TM_from_str "1RB1RE_0RC0RG_0RD0LF_0LE---_1LB1LC_1LA0LF_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11670_01 : ~halts (TM_from_str "1RB1RE_0RC0RG_0RD0LF_0LE---_1LB1LC_1LA0RD_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11670_02 : ~halts (TM_from_str "1RB1RE_0RC0RG_0RD0LF_0LE---_1LB1LC_1LA1LB_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11670_03 : ~halts (TM_from_str "1RB1RE_0RC0RG_0RD0LF_0LE---_1LB1LF_1LA0LF_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11670_04 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LB0LD_1LE0LF_1RA0LD_1LB0RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11670_05 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LB0LD_1LE0LF_1RA0LD_1LB1LE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11670_06 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LB0LD_1LE0LF_1RA0LD_1LG0RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11670_07 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LB0LD_1LE0LF_1RA0LD_1LG0RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11670_08 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LB0LD_1LE0LF_1RA0LD_1LG1LE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_11670_09 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LB0LD_1LE0LF_1RA1RF_0LB1LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_11670_10 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LB0LD_1LE0LF_1RA1RF_1LB1LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_11670_11 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD---_0LE0LE_0LF1RC_1LG1LA_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD---_0RE0RE_0RF1LC_1RG1RA_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11670_12 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD---_0LE0RA_1LF0RC_1RD0LE_0RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_11670_13 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD---_1RD0LE_0LF1RC_1LG1LA_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD---_1LD0RE_0RF1LC_1RG1RA_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_11670_14 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0LB_1RA0LF_0LD---_1RG1LG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
