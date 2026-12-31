(* SBC7_17473.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17473) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17473_00 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0RA_1LE---_1RB0LF_1LG0RE_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD0LA_1RE---_1LB0RF_1RG0LE_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17473_01 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0RA_1LE---_1RC0LF_1LG0RA_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD0LA_1RE---_1LC0RF_1RG0LA_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17473_02 : ~halts (TM_from_str "1RB0LD_0RC0RC_1LD0RF_0LE1LB_1RA1LF_0LA1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LC_1RD0LF_0RE1RB_1LA1RF_0RA1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17473_03 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD0RF_0LE1LB_0RA1LF_0LA1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD0LF_0RE1RB_0LA1RF_0RA1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17473_04 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD0RG_1LE0RA_0LG0RF_---0LC_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD0LG_1RE0LA_0RG0LF_---0RC_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E D [0] [1] [0;1;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17473_05 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0LA_0LE1RC_1LA1LG_0RA---_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0RA_0RE1LC_1RA1RG_0LA---_0LG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17473_06 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0LA_1LE1RC_1LA0LF_0RG0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0RA_1RE1LC_1RA0RF_0LG0LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17473_07 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0LA_1LE1RC_1LA1LG_0RA0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0RA_1RE1LC_1RA1RG_0LA0LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17473_08 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0LA_1LE1RC_1LA1LG_1RG0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0RA_1RE1LC_1RA1RG_1LG0LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17473_09 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0LA_1LE1RC_1LA1RG_---0RA_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0RA_1RE1LC_1RA1LG_---0LA_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17473_10 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0RD_0LE1RB_1LF1LC_1RE1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0LD_0RE1LB_1RF1RC_1LE1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_17473_11 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1LD_0LE0LE_1LA1LF_1LC---_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD1RD_0RE0RE_1RA1RF_1RC---_0LA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;0] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17473_12 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1RB_0LE0LF_1LA1LF_1LA---_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD1LB_0RE0RF_1RA1RF_1RA---_0LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17473_13 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LD1RF_0LE0LE_1LB0LF_0RB0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RA_1RD1LF_0RE0RE_1RB0RF_0LB0LG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G B E [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17473_14 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LD1RF_0LE0RF_1LB0RC_0RB0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RA_1RD1LF_0RE0LF_1RB0LC_0LB0LG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G B E [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.
