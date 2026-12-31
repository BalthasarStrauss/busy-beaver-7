(* SBC7_15165.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15165) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15165_00 : ~halts (TM_from_str "1RB0RG_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15165_01 : ~halts (TM_from_str "1RB0RG_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15165_02 : ~halts (TM_from_str "1RB0RG_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RA_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15165_03 : ~halts (TM_from_str "1RB0RG_1LC0LA_0LD0RC_1RE1LF_0RB0LG_0LE0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RA_0RD0LC_1LE1RF_0LB0RG_0RE0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15165_04 : ~halts (TM_from_str "1RB0RG_1LC0LA_0LD0RC_1RE1LF_0RB1LA_0LE0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RA_0RD0LC_1LE1RF_0LB1RA_0RE0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15165_05 : ~halts (TM_from_str "1RB0RG_1LC0LA_0LG1RD_---0RE_0LF1RB_0RB0LC_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RA_0RG1LD_---0LE_0RF1LB_0LB0RC_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15165_06 : ~halts (TM_from_str "1RB0RG_1LC0LA_1LE1LD_0RE0LC_1LD1LF_1RA---_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RA_1RE1RD_0LE0RC_1RD1RF_1LA---_0RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15165_07 : ~halts (TM_from_str "1RB0RG_1LC0LA_1RF0LD_0RE0LF_0LC0RA_1RB0LA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15165_08 : ~halts (TM_from_str "1RB0RG_1LC0LA_1RF0LD_0RE0LF_0LC0RA_1RB0LF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15165_09 : ~halts (TM_from_str "1RB0RG_1LC0LA_1RF0LD_0RE0LF_0LC0RA_1RB1LC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15165_10 : ~halts (TM_from_str "1RB0RG_1LC0LA_1RF0LD_1RE0LD_0RF1LC_0LB1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_15165_11 : ~halts (TM_from_str "1RB0RG_1LC0LB_1LD0LB_1RE0RD_1RF1RD_0RA0RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E F [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15165_12 : ~halts (TM_from_str "1RB0RG_1LC0LB_1RE1LD_0LB0RC_1RF0RE_1RA1RD_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15165_13 : ~halts (TM_from_str "1RB0RG_1LC0LC_1RD1LC_0LA1RE_0RF1LB_---1LG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15165_14 : ~halts (TM_from_str "1RB0RG_1LC0LC_1RD1LC_0LA1RE_1RF1LB_---0RG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
