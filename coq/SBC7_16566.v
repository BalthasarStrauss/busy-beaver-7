(* SBC7_16566.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16566) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16566_00 : ~halts (TM_from_str "1RB1LG_1LC1RE_1RF0LD_1LE1LC_0RF0RA_1RB1RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16566_01 : ~halts (TM_from_str "1RB1LG_1LC1RE_1RG0LD_1LA---_1LF0RB_1RB1LF_0LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16566_02 : ~halts (TM_from_str "1RB1LG_1LC1RF_---0LD_1LE0RA_1LA0LG_0LD1RF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_---0RD_1RE0LA_1RA0RG_0RD1LF_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16566_03 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LA0RD_1LF0LE_1RF---_0RB0LC_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_0RA0LD_1RF0RE_1LF---_0LB0RC_0RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16566_04 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LD0LC_0RE1LF_1LA0RA_0RA0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_0RD0RC_0LE1RF_1RA0LA_0LA0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16566_05 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LE0LD_0RC0LD_1LA---_0RA0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_0RE0RD_0LC0RD_1RA---_0LA0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_16566_06 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LE0LD_0RC0LE_1LA---_0RA0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_0RE0RD_0LC0RE_1RA---_0LA0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16566_07 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LE0RD_0RB0LD_1RD0LA_0RC1RC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16566_08 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LE0RD_0RB1LC_1RD0LA_0RC1RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_16566_09 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LE1RD_0LE0LD_1LA0RC_0RG---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_0RE1LD_0RE0RD_1RA0LC_0LG---_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E C [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16566_10 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LF0RD_0RB1RE_1LB---_1RD0LA_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_16566_11 : ~halts (TM_from_str "1RB1LG_1LC1RF_0RA0LD_0LE0LG_1LA0RF_1RG---_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B C [1] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_16566_12 : ~halts (TM_from_str "1RB1LG_1LC1RF_0RA0LD_0LE0RC_1LA0RF_1RG---_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B C [1] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16566_13 : ~halts (TM_from_str "1RB1LG_1LC1RF_0RA0RD_0RB1RE_1LB---_1RD0LA_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_16566_14 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LA0RD_0LC1RE_0LC0LE_0RG---_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_1RA0LD_0RC1LE_0RC0RE_0LG---_1RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C D [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.
