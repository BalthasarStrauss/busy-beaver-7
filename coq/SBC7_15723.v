(* SBC7_15723.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15723) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15723_00 : ~halts (TM_from_str "1RB1LD_0RC0RB_1RD1RA_0LA1RE_0RG0LF_0RA0LE_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15723_01 : ~halts (TM_from_str "1RB1LD_0RC0RB_1RD1RE_0LA0RG_1LF1RF_1RA1LB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_15723_02 : ~halts (TM_from_str "1RB1LD_0RC0RB_1RD1RG_0LE0LF_1LA1RF_0RD---_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_15723_03 : ~halts (TM_from_str "1RB1LD_0RC0RB_1RD1RG_0LE0LF_1LA1RF_0RD---_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15723_04 : ~halts (TM_from_str "1RB1LD_0RC0RC_0RD0LB_1LE0RG_0LF---_0LA0LE_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_0LD0RB_1RE0LG_0RF---_0RA0RE_1RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15723_05 : ~halts (TM_from_str "1RB1LD_0RC0RC_0RD0RG_1LE1LB_0LF---_0LA0LE_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_0LD0LG_1RE1RB_0RF---_0RA0RE_1RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15723_06 : ~halts (TM_from_str "1RB1LD_0RC0RC_0RD0RG_1LE1LB_0LF---_0LA0LE_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_0LD0LG_1RE1RB_0RF---_0RA0RE_1RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15723_07 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LB0RD_1LE0RG_0LF---_0LA0LE_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_1RB0LD_1RE0LG_0RF---_0RA0RE_1RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15723_08 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LD1RE_0LA0RF_0RD0RG_0RC0LC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15723_09 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LD1RE_0LA1RG_0RF1RD_1LA0RB_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=111011 d1a=111 *)
Lemma sbc7_15723_10 : ~halts (TM_from_str "1RB1LD_0RC0RC_1RD0RG_1LE1LB_0LF1LD_1LA0LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_1LD0LG_1RE1RB_0RF1RD_1RA0RE_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_15723_11 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LA0RG_0LE1RE_0RF0LC_1LC1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LD_1RA0LG_0RE1LE_0LF0RC_1RC1LB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15723_12 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LC0LA_0RE0LA_1RB0LF_0LG---_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LD_1RC0RA_0LE0RA_1LB0RF_0RG---_1RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15723_13 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LC0LA_0RE0LA_1RB0LF_0LG---_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LD_1RC0RA_0LE0RA_1LB0RF_0RG---_1LF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_15723_14 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LD0LE_0LA0LF_1RF---_0RA0LG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.
