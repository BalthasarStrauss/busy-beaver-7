(* SBC7_17922.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17922) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17922_00 : ~halts (TM_from_str "1RB0RE_0LC0LE_1LE1LD_1LB1LG_0LF1LE_1RG1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RE_1RE1RD_1RB1RG_0RF1RE_1LG1LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17922_01 : ~halts (TM_from_str "1RB0RE_0LC0RA_0LE1RD_1LE---_1RB0LF_1LG1LD_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_0RE1LD_1RE---_1LB0RF_1RG1RD_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A G E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17922_02 : ~halts (TM_from_str "1RB0RE_0LC0RA_0LE1RD_1LE0LC_1RB0LF_1LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_0RE1LD_1RE0RC_1LB0RF_1RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17922_03 : ~halts (TM_from_str "1RB0RE_0LC0RA_0LE1RD_1LE0LC_1RB0LF_1LD1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_0RE1LD_1RE0RC_1LB0RF_1RD1RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17922_04 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LA1RD_1LE0LG_1RB0LF_1LD1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_1RA1LD_1RE0RG_1LB0RF_1RD1RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17922_05 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LE1RD_1LE0LG_1RB0LF_1LD1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_1RE1LD_1RE0RG_1LB0RF_1RD1RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17922_06 : ~halts (TM_from_str "1RB0RE_0LC0RB_1LD0LB_1RA0LF_0RF---_1LE1RG_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LB_1RD0RB_1LA0RF_0LF---_1RE1LG_1RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G B F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17922_07 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LD1LC_0LE0LA_1LF1RA_1LG---_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LC_1RD1RC_0RE0RA_1RF1LA_1RG---_0LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17922_08 : ~halts (TM_from_str "1RB0RE_0LC1LA_0RF0LD_0LE---_1RC1LB_1LG0RG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RA_0LF0RD_0RE---_1LC1RB_1RG0LG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17922_09 : ~halts (TM_from_str "1RB0RE_0LC1LA_0RF0LD_0LE---_1RC1LB_1LG0RG_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RA_0LF0RD_0RE---_1LC1RB_1RG0LG_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17922_10 : ~halts (TM_from_str "1RB0RE_0LC1LA_0RG0LD_0LE1LF_1RF1LB_0RG---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RA_0LG0RD_0RE1RF_1LF1RB_0LG---_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_17922_11 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RD1LD_1LC1LA_0RB1RF_---1RG_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RB_1LD1RD_1RC1RA_0LB1LF_---1LG_0LC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D B [1] [1] [1;0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17922_12 : ~halts (TM_from_str "1RB0RE_0LC1LE_0RD1RC_1LA0LD_1RG0LF_1LE1LB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RE_0LD1LC_1RA0RD_1LG0RF_1RE1RB_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E F [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_17922_13 : ~halts (TM_from_str "1RB0RE_0LC1LE_1LF1LD_0RE0LG_0RF1LF_1RA0LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RE_1RF1RD_0LE0RG_0LF1RF_1LA0RB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_17922_14 : ~halts (TM_from_str "1RB0RE_0LC1LE_1LF1LD_0RE0LG_0RF1LF_1RA0LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RE_1RF1RD_0LE0RG_0LF1RF_1LA0RB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.
