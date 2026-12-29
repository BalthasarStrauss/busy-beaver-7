(* SBC7_7706.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7706) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7706_00 : ~halts (TM_from_str "1RB1LC_1LA0RA_0RD1LF_0LE1RD_1LG1RA_---0LG_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_0LD1RF_0RE1LD_1RG1LA_---0RG_0RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7706_01 : ~halts (TM_from_str "1RB1LC_1LA0RA_1LD---_0RE1RD_1LE1LF_0LB0LG_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_1RD---_0LE1LD_1RE1RF_0RB0RG_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_7706_02 : ~halts (TM_from_str "1RB1LC_1LA0RA_1LD1LE_1LA1RD_---1LF_0LB0LG_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_1RD1RE_1RA1LD_---1RF_0RB0RG_1RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C E (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7706_03 : ~halts (TM_from_str "1RB1LC_1LA0RA_1LD1LE_1RB1RD_0LB0LF_1LE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_1RD1RE_1LB1LD_0RB0RF_1RE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7706_04 : ~halts (TM_from_str "1RB1LC_1LA0RA_1RD0LC_1LA0RE_---1RF_1RB0RG_0LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7706_05 : ~halts (TM_from_str "1RB1LC_1LA0RA_1RD0LC_1LA0RE_---1RF_1RB0RG_0LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7706_06 : ~halts (TM_from_str "1RB1LC_1LA0RA_1RD0LF_1LE1RD_1LG1LC_---0RD_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_1LD0RF_1RE1LD_1RG1RC_---0LD_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E C (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_7706_07 : ~halts (TM_from_str "1RB1LC_1LA0RA_1RD1LE_1LA1RD_---1LF_0LB0LG_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_1LD1RE_1RA1LD_---1RF_0RB0RG_1RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C E (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7706_08 : ~halts (TM_from_str "1RB1LC_1LA0RA_1RD1LF_0RE1RD_0LA---_0LB0LG_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_1LD1RF_0LE1LD_0RA---_0RB0RG_1RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7706_09 : ~halts (TM_from_str "1RB1LC_1LA0RA_1RD1LF_1LE1RD_1LG1LC_---1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LA_1LD1RF_1RE1LD_1RG1RC_---1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E C (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7706_10 : ~halts (TM_from_str "1RB1LC_1LA0RC_0LD0RF_1LE---_1LF0RF_0RG0LC_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_0RD0LF_1RE---_1RF0LF_0LG0RC_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7706_11 : ~halts (TM_from_str "1RB1LC_1LA0RC_0LD0RF_1LE---_1LF0RF_0RG0LC_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_0RD0LF_1RE---_1RF0LF_0LG0RC_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7706_12 : ~halts (TM_from_str "1RB1LC_1LA0RC_0LD1RB_0RE---_1LF1RE_1RE1LG_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_0RD1LB_0LE---_1RF1LE_1LE1RG_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7706_13 : ~halts (TM_from_str "1RB1LC_1LA0RC_0LD1RB_1RE---_1RF1LG_1LE1RF_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_0RD1LB_1LE---_1LF1RG_1RE1LF_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_7706_14 : ~halts (TM_from_str "1RB1LC_1LA0RC_0LD1RD_0RE1LF_1LB1RB_0LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_0RD1LD_0LE1RF_1RB1LB_0RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.
