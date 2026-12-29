(* SBC7_4475.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4475) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4475_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA0LD_1LE1LA_1LF1LC_1RB1LF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LA0RD_1RE1RA_1RF1RC_1LB1RF_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4475_01 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA0LD_1LE1LF_0LC1LC_1RB1LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LA0RD_1RE1RF_0RC1RC_1LB1RA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4475_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA0LD_1LE1LF_0RB1LC_1RB1LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LA0RD_1RE1RF_0LB1RC_1LB1RA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4475_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA0LD_1LE1LF_0RD1LC_1RB1LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LA0RD_1RE1RF_0LD1RC_1LB1RA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4475_04 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA0LD_1LE1LF_0RF1LC_1RB1LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LA0RD_1RE1RF_0LF1RC_1LB1RA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4475_05 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA0LD_1LE1LF_1LA1LC_1RB1LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LA0RD_1RE1RF_1RA1RC_1LB1RA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4475_06 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA0LD_1LE1LF_1LF1LC_1RB1LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LA0RD_1RE1RF_1RF1RC_1LB1RA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4475_07 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA0LD_1LE1LF_1RC1LC_1RB1LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LA0RD_1RE1RF_1LC1RC_1LB1RA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4475_08 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RB0LD_1LE1LF_0RF1LB_0LA1RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LB0RD_1RE1RF_0LF1RB_0RA1LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_4475_09 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RB1LD_0LE---_1LA1LE_1RB0RC_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LB1RD_0RE---_1RA1RE_1LB0LC_1LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_4475_10 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RB1LD_0LE0LA_1RA0LF_0RD0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LB1RD_0RE0RA_1LA0RF_0LD0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_4475_11 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RB1LD_0LE0LA_1RA0LF_1RA0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LB1RD_0RE0RA_1LA0RF_1LA0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_4475_12 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RB1LD_0LE0LA_1RC0LF_0RD0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LB1RD_0RE0RA_1LC0RF_0LD0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_4475_13 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RB1LD_0LE0LA_1RC0LF_1RA0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LB1RD_0RE0RA_1LC0RF_1LA0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_4475_14 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RB1LD_0LE0LA_1RC0LF_1RC0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LB1RD_0RE0RA_1LC0RF_1LC0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.
