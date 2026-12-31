(* SBC7_15616.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15616) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15616_00 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD0LE_1RC1LF_---1RD_1LB0LD_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD0RE_1LC1RF_---1LD_1RB0RD_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15616_01 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD0LE_1RC1LF_---1RD_1LB0LD_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD0RE_1LC1RF_---1LD_1RB0RD_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15616_02 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD1LE_0LE0LC_1LF0RD_0LB---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD1RE_0RE0RC_1RF0LD_0RB---_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15616_03 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD1LE_0LE0LC_1LF0RD_0LB---_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD1RE_0RE0RC_1RF0LD_0RB---_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15616_04 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD1LE_0LE0LC_1LF0RD_0RB---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD1RE_0RE0RC_1RF0LD_0LB---_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_15616_05 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD1RE_1RA0RB_0LF0LE_1LA---_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [1] [0] [1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15616_06 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RC1RD_0RB0LE_---0LF_0RA1LF_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15616_07 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD---_0RA1RE_1RG1LF_1LB0LE_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD---_0LA1LE_1LG1RF_1RB0RE_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15616_08 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD---_1RF1LE_1LB0LD_1LD0LB_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD---_1LF1RE_1RB0RD_1RD0RB_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15616_09 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LE_0LE1LE_---1LF_0LB0LC_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RE_0RE1RE_---1RF_0RB0RC_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15616_10 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LE_0LE1LE_---1LF_0LB0LC_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RE_0RE1RE_---1RF_0RB0RC_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15616_11 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LE_1RA1LE_---1LF_0LB0LC_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RE_1LA1RE_---1RF_0RB0RC_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15616_12 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LE_1RA1LE_---1LF_0LB0LC_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RE_1LA1RE_---1RF_0RB0RC_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15616_13 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD1LD_1RB0LE_0RB1RF_0RF1RC_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_15616_14 : ~halts (TM_from_str "1RB1LC_1LA1LC_0LD0LE_0RE0LB_1RF---_0RG1LC_1RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RC_0RD0RE_0LE0RB_1LF---_0LG1RC_1LC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D A [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
