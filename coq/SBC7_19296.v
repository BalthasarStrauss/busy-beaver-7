(* SBC7_19296.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19296) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19296_00 : ~halts (TM_from_str "1RB1LA_0RC1LG_0RD0RG_1LD1LE_0LF---_0LA0LD_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1RG_0LD0LG_1RD1RE_0RF---_0RA0RD_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=1 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19296_01 : ~halts (TM_from_str "1RB1LA_0RC1RB_0RD1RC_1LE0LB_1LF0LG_0LE---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LB_0LD1LC_1RE0RB_1RF0RG_0RE---_1RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 1%nat D F E [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=1 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19296_02 : ~halts (TM_from_str "1RB1LA_0RC1RB_0RD1RC_1LE0RD_1LF0LG_0LE---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LB_0LD1LC_1RE0LD_1RF0RG_0RE---_1RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 1%nat D F E [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19296_03 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD0RA_0LE---_1RG0LF_1LD0LB_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19296_04 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD0RG_0LE---_0LF1LE_1LA0LD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD0LG_0RE---_0RF1RE_1RA0RD_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19296_05 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD0RG_0LE---_0LF1LE_1RG0LD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD0LG_0RE---_0RF1RE_1LG0RD_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19296_06 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_0RF---_0LG1RA_1LF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19296_07 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF0LG_0LE1LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19296_08 : ~halts (TM_from_str "1RB1LA_0RC1RD_0LD---_1LE0RF_0LC1LA_0RG1RD_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19296_09 : ~halts (TM_from_str "1RB1LA_0RC1RD_0LD---_1LE0RF_0LC1RA_0RG1RD_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19296_10 : ~halts (TM_from_str "1RB1LA_0RC1RD_0RD0LE_0RE0RB_0LF---_1LG1RD_1LB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19296_11 : ~halts (TM_from_str "1RB1LA_0RC1RE_0LC1LD_1RA0LC_---0RF_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19296_12 : ~halts (TM_from_str "1RB1LA_0RC1RE_0LC1LD_1RA0LC_---0RF_1RD1RG_1RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19296_13 : ~halts (TM_from_str "1RB1LA_0RC1RE_0LC1LD_1RA0LC_---1LF_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_19296_14 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LE_1LC1RF_1LD1RG_---1LE_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E G [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.
