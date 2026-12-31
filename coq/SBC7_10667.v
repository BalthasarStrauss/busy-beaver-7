(* SBC7_10667.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10667) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_10667_00 : ~halts (TM_from_str "1RB1RB_0RC1RE_1LD1RG_0LE0RF_1RF1LD_0RA0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_10667_01 : ~halts (TM_from_str "1RB1RB_0RC1RE_1LD1RG_0LE0RF_1RF1RC_0RA0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10667_02 : ~halts (TM_from_str "1RB1RB_0RC1RF_0LD0RE_1LE---_0LG1RF_0LA0RD_0RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_10667_03 : ~halts (TM_from_str "1RB1RB_0RC1RF_0LD0RG_1RE1LA_0RF---_1LC1RA_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_10667_04 : ~halts (TM_from_str "1RB1RB_0RC1RF_0LD1RB_1LE0RC_1RA1LC_0RD0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10667_05 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LC1LD_0LE0LF_1LA0LC_0RB0LG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LF_1RC1RD_0RE0RF_1RA0RC_0LB0RG_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10667_06 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LC1LD_0LE0LG_1LA0LC_0RB0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LF_1RC1RD_0RE0RG_1RA0RC_0LB0RB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10667_07 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LC1LD_0LE0LG_1LA0LC_0RB0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LF_1RC1RD_0RE0RG_1RA0RC_0LB0RB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10667_08 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LC1LD_0LE0LG_1LA0LC_0RB0LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LF_1RC1RD_0RE0RG_1RA0RC_0LB0RB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10667_09 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LC1LD_0LE0LG_1LA0LC_0RB0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LF_1RC1RD_0RE0RG_1RA0RC_0LB0LB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10667_10 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LC1LD_0LE0LG_1LA0LC_0RB0RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LF_1RC1RD_0RE0RG_1RA0RC_0LB0LB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10667_11 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LC1LD_0LE0LG_1LA0LC_0RB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LF_1RC1RD_0RE0RG_1RA0RC_0LB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10667_12 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LC1LD_0LE0LG_1LA0LC_0RB0RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LF_1RC1RD_0RE0RG_1RA0RC_0LB0LB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10667_13 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LC1LD_0LE0LG_1LA0LC_1LB0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LF_1RC1RD_0RE0RG_1RA0RC_1RB0LB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10667_14 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LC1LD_0LE0LG_1LA0LC_1LB0RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LF_1RC1RD_0RE0RG_1RA0RC_1RB0LB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
