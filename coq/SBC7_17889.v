(* SBC7_17889.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17889) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_17889_00 : ~halts (TM_from_str "1RB0RC_1LA1LE_0RB1RD_0LA0RG_1LD0LF_0LE---_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_0LB1LD_0RA0LG_1RD0RF_0RE---_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_17889_01 : ~halts (TM_from_str "1RB0RC_1LA1LE_0RB1RD_0LA0RG_1LD0LF_0LE---_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_0LB1LD_0RA0LG_1RD0RF_0RE---_1LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17889_02 : ~halts (TM_from_str "1RB0RC_1LA1LE_1LD1RC_1LB1RA_0LB0LF_1LG0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_1RD1LC_1RB1LA_0RB0RF_1RG0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17889_03 : ~halts (TM_from_str "1RB0RC_1LA1LE_1RA0RD_1RE0LF_1LD0LG_1LE---_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_1LA0LD_1LE0RF_1RD0RG_1RE---_0LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [0;1] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;1;0;1] [0;1] [0;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17889_04 : ~halts (TM_from_str "1RB0RC_1LA1LE_1RA0RD_1RE0LF_1LD0LG_1LE---_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_1LA0LD_1LE0RF_1RD0RG_1RE---_1LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [0;1] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;1;0;1] [0;1] [0;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=- *)
Lemma sbc7_17889_05 : ~halts (TM_from_str "1RB0RC_1LA1LF_---1RD_1LE0RC_0RB1RE_1LB1LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RF_---1LD_1RE0LC_0LB1LE_1RB1RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=- *)
Lemma sbc7_17889_06 : ~halts (TM_from_str "1RB0RC_1LA1LF_---1RD_1RE0RC_0RB0LC_1LB1LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RF_---1LD_1LE0LC_0LB0RC_1RB1RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=- *)
Lemma sbc7_17889_07 : ~halts (TM_from_str "1RB0RC_1LA1LF_---1RD_1RE0RC_0RB1RE_1LB1LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RF_---1LD_1LE0LC_0LB1LE_1RB1RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_17889_08 : ~halts (TM_from_str "1RB0RC_1LA1LF_0LE1RD_1LE0RA_1LB0LC_1LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RF_0RE1LD_1RE0LA_1RB0RC_1RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17889_09 : ~halts (TM_from_str "1RB0RC_1LA1LF_0LE1RD_1LE0RA_1LB0LC_1LG0RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RF_0RE1LD_1RE0LA_1RB0RC_1RG0LC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17889_10 : ~halts (TM_from_str "1RB0RC_1LA1LF_0LE1RD_1LE0RA_1LB0LC_1LG1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RF_0RE1LD_1RE0LA_1RB0RC_1RG1LD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17889_11 : ~halts (TM_from_str "1RB0RC_1LA1LF_0LE1RD_1LE0RA_1LB0LC_1RE0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RF_0RE1LD_1RE0LA_1RB0RC_1LE0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17889_12 : ~halts (TM_from_str "1RB0RC_1LA1LF_0LE1RD_1LE0RA_1LB0LC_1RE1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RF_0RE1LD_1RE0LA_1RB0RC_1LE1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17889_13 : ~halts (TM_from_str "1RB0RC_1LA1LF_0LE1RD_1LE0RA_1LB0LC_1RE1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RF_0RE1LD_1RE0LA_1RB0RC_1LE1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17889_14 : ~halts (TM_from_str "1RB0RC_1LA1LF_0LE1RD_1LE0RA_1LB1LC_1LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RF_0RE1LD_1RE0LA_1RB1RC_1RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;1;0;1] 15000%N. Qed.
