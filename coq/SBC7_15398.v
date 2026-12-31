(* SBC7_15398.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15398) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15398_00 : ~halts (TM_from_str "1RB1LC_0LC---_1LE1RD_0RC0LF_0LA1LG_0RG0RF_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RE1LD_0LC0RF_0RA1RG_0LG0LF_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15398_01 : ~halts (TM_from_str "1RB1LC_0LC---_1LE1RD_0RC0LG_0RE1LF_0LA1LB_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RE1LD_0LC0RG_0LE1RF_0RA1RB_0LF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15398_02 : ~halts (TM_from_str "1RB1LC_0LC---_1LE1RD_0RC1LF_0LA0LG_0LE1RF_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RE1LD_0LC1RF_0RA0RG_0RE1LF_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15398_03 : ~halts (TM_from_str "1RB1LC_0LC---_1LE1RD_0RC1LF_0LA0LG_0LE1RF_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RE1LD_0LC1RF_0RA0RG_0RE1LF_0LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15398_04 : ~halts (TM_from_str "1RB1LC_0LC---_1LF0RD_1LE0RG_1RE0RC_0LA1LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RF0LD_1RE0LG_1LE0LC_0RA1RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15398_05 : ~halts (TM_from_str "1RB1LC_0LC---_1LF0RD_1LE0RG_1RE0RC_0RF1LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RF0LD_1RE0LG_1LE0LC_0LF1RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_15398_06 : ~halts (TM_from_str "1RB1LC_0LC---_1LF1RD_0RE0RB_0RC0LF_0LG0LD_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RF1LD_0LE0LB_0LC0RF_0RG0RD_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15398_07 : ~halts (TM_from_str "1RB1LC_0LC---_1RC1LD_1LE1RF_0LF1RG_1RG0RD_0RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15398_08 : ~halts (TM_from_str "1RB1LC_0LC---_1RE1LD_0LC0RE_0RF0LA_1RA1RG_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15398_09 : ~halts (TM_from_str "1RB1LC_0LC---_1RE1LD_0LC0RE_0RF0LA_1RA1RG_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15398_10 : ~halts (TM_from_str "1RB1LC_0LC---_1RF1LD_1LE1RF_0LF1RG_1RG0RD_0RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15398_11 : ~halts (TM_from_str "1RB1LC_0LC0LA_0LD0RC_1RE0LG_1RF---_1LB1LC_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RA_0RD0LC_1LE0RG_1LF---_1RB1RC_0RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F D F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15398_12 : ~halts (TM_from_str "1RB1LC_0LC0LA_0LE0RD_1LE1RB_1RF0LG_1LB0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RA_0RE0LD_1RE1LB_1LF0RG_1RB0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15398_13 : ~halts (TM_from_str "1RB1LC_0LC0LA_0LE1RD_0RC0LF_1RF0LG_1LB0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RA_0RE1LD_0LC0RF_1LF0RG_1RB0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15398_14 : ~halts (TM_from_str "1RB1LC_0LC0LA_0LE1RD_0RC1LF_1RF0LG_1LB0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RA_0RE1LD_0LC1RF_1LF0RG_1RB0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
