(* SBC7_14644.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14644) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14644_00 : ~halts (TM_from_str "1RB0RC_1LA1LE_0LB1RD_0RE0RC_1LF0LG_0LB0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_0RB1LD_0LE0LC_1RF0RG_0RB0RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14644_01 : ~halts (TM_from_str "1RB0RC_1LA1LE_0LB1RD_0RE0RC_1LF0LG_0LB0LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_0RB1LD_0LE0LC_1RF0RG_0RB0RF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14644_02 : ~halts (TM_from_str "1RB0RC_1LA1LE_0LB1RD_0RE0RC_1LF1LG_0LB0LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_0RB1LD_0LE0LC_1RF1RG_0RB0RC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14644_03 : ~halts (TM_from_str "1RB0RC_1LA1LE_0LB1RD_0RE0RC_1LF1LG_0LB0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_0RB1LD_0LE0LC_1RF1RG_0RB0RF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14644_04 : ~halts (TM_from_str "1RB0RC_1LA1LE_0LG1LD_0RB---_0LF0RE_1RA1LC_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_0RG1RD_0LB---_0RF0LE_1LA1RC_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14644_05 : ~halts (TM_from_str "1RB0RC_1LA1LE_0LG1LD_0RB---_0LF0RE_1RG1LC_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_0RG1RD_0LB---_0RF0LE_1LG1RC_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_14644_06 : ~halts (TM_from_str "1RB0RC_1LA1LE_0RB1RD_0LA0RG_1LD0LF_0LE---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_0LB1LD_0RA0LG_1RD0RF_0RE---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14644_07 : ~halts (TM_from_str "1RB0RC_1LA1LE_1LD1RD_0LE0RG_1RA1LF_0LD0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_1RD1LD_0RE0LG_1LA1RF_0RD0RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14644_08 : ~halts (TM_from_str "1RB0RC_1LA1LE_1LD1RD_0LE0RG_1RA1LF_0LD1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_1RD1LD_0RE0LG_1LA1RF_0RD1LD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_14644_09 : ~halts (TM_from_str "1RB0RC_1LA1LF_0LE1RD_1LE0RA_1LB0LC_1LG0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RF_0RE1LD_1RE0LA_1RB0RC_1RG0LC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14644_10 : ~halts (TM_from_str "1RB0RC_1LA1LF_0LG1LD_0LE---_1RA1LC_0LE0RF_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RF_0RG1RD_0RE---_1LA1RC_0RE0LF_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14644_11 : ~halts (TM_from_str "1RB0RC_1LA1LF_0LG1LD_0LE---_1RA1LC_0LE0RF_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RF_0RG1RD_0RE---_1LA1RC_0RE0LF_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14644_12 : ~halts (TM_from_str "1RB0RC_1LA1LF_1RG0RD_0LE0LB_1RF1LB_1RC1LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RF_1LG0LD_0RE0RB_1LF1RB_1LC1RD_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14644_13 : ~halts (TM_from_str "1RB0RC_1LA1LG_0LA0RD_1LE1RA_0LF0LE_0LB---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_0RA0LD_1RE1LA_0RF0RE_0RB---_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F D [0] [0] [0;1;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14644_14 : ~halts (TM_from_str "1RB0RC_1LA1LG_0LF1LD_0LE---_1RF1LC_1RB0LD_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_0RF1RD_0RE---_1LF1RC_1LB0RD_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
