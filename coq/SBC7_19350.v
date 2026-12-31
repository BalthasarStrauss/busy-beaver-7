(* SBC7_19350.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19350) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19350_00 : ~halts (TM_from_str "1RB1LB_0LC0LC_0RD0RD_1RE0LB_1LF0RA_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RC_0LD0LD_1LE0RB_1RF0LA_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19350_01 : ~halts (TM_from_str "1RB1LB_0LC0LC_1LD0RD_1RE1LF_1LA0RA_0LG---_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RC_1RD0LD_1LE1RF_1RA0LA_0RG---_0RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E B F [1] [1] [0;0;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19350_02 : ~halts (TM_from_str "1RB1LB_0LC0LC_1RB0RD_1RE0LB_1LF0RA_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RC_1LB0LD_1LE0RB_1RF0LA_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19350_03 : ~halts (TM_from_str "1RB1LB_0LC0LD_0RA0RD_1RE1RC_1LF0LD_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RD_0LA0LD_1LE1LC_1RF0RD_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19350_04 : ~halts (TM_from_str "1RB1LB_0LC0LD_0RC1LD_1RE0LA_---0RF_0RG1RF_1LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RD_0LC1RD_1LE0RA_---0LF_0LG1LF_1RG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F B A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19350_05 : ~halts (TM_from_str "1RB1LB_0LC0LD_0RD0RB_1RE0LF_1LD0RA_0LG---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RD_0LD0LB_1LE0RF_1RD0LA_0RG---_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G B [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19350_06 : ~halts (TM_from_str "1RB1LB_0LC0LD_0RD0RB_1RE0LF_1LD0RA_0LG---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RD_0LD0LB_1LE0RF_1RD0LA_0RG---_1RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G B [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19350_07 : ~halts (TM_from_str "1RB1LB_0LC0LD_0RD0RB_1RE0LF_1LD0RA_0LG---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RD_0LD0LB_1LE0RF_1RD0LA_0RG---_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G B [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19350_08 : ~halts (TM_from_str "1RB1LB_0LC0LD_0RD0RB_1RE0RD_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RD_0LD0LB_1LE0LD_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19350_09 : ~halts (TM_from_str "1RB1LB_0LC0LD_0RD0RB_1RE0RF_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RD_0LD0LB_1LE0LF_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19350_10 : ~halts (TM_from_str "1RB1LB_0LC0LD_0RD0RB_1RE1LA_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RD_0LD0LB_1LE1RA_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B F [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19350_11 : ~halts (TM_from_str "1RB1LB_0LC0LD_0RD0RB_1RE1RB_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RD_0LD0LB_1LE1LB_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19350_12 : ~halts (TM_from_str "1RB1LB_0LC0LD_0RD1LC_1RE0RD_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RD_0LD1RC_1LE0LD_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19350_13 : ~halts (TM_from_str "1RB1LB_0LC0LD_0RF0LD_1LA1LE_1RF---_1LC0RG_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RD_0LF0RD_1RA1RE_1LF---_1RC0LG_1LF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19350_14 : ~halts (TM_from_str "1RB1LB_0LC0LE_0RE1RD_0LA---_1RF0RA_1LG1RC_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RE_0LE1LD_0RA---_1LF0LA_1RG1LC_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G E [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.
