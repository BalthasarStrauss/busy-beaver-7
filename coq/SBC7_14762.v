(* SBC7_14762.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14762) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_14762_00 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD1LC_1RE0LB_1RG0RF_---1RA_0LB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E B [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14762_01 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RA1LD_0LE0RC_1LF---_1LG0RG_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1LA1RD_0RE0LC_1RF---_1RG0LG_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14762_02 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RC0LD_1LE1LA_0LC1LF_0LC0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1LC0RD_1RE1RA_0RC1RF_0RC0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14762_03 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RC0LD_1LE1LA_0RE1LF_0LC1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1LC0RD_1RE1RA_0LE1RF_0RC1RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14762_04 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RG0LD_0RE1RF_1LF1RC_0LC---_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14762_05 : ~halts (TM_from_str "1RB0RD_1LC0RB_0LE1LD_1LA0LF_0RA1LD_0LG---_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LB_0RE1RD_1RA0RF_0LA1RD_0RG---_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14762_06 : ~halts (TM_from_str "1RB0RD_1LC0RB_0LG1LD_0LE0LA_0LF---_0RF0LG_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LB_0RG1RD_0RE0RA_0RF---_0LF0RG_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_14762_07 : ~halts (TM_from_str "1RB0RD_1LC0RC_0LE0LD_1RE1LF_1RA0LG_0LA0LC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_0RE0RD_1LE1RF_1LA0RG_0RA0RC_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14762_08 : ~halts (TM_from_str "1RB0RD_1LC0RC_0LE0RA_1LB0RB_1LF---_1LG0RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_0RE0LA_1RB0LB_1RF---_1RG0LG_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E C [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14762_09 : ~halts (TM_from_str "1RB0RD_1LC0RC_0LE0RD_0RB1RD_1LA1LF_0LG---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_0RE0LD_0LB1LD_1RA1RF_0RG---_1RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14762_10 : ~halts (TM_from_str "1RB0RD_1LC0RC_0LE1LD_0RB0LG_1RD1LF_0LD0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_0RE1RD_0LB0RG_1LD1RF_0RD0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_14762_11 : ~halts (TM_from_str "1RB0RD_1LC0RC_0RA1LD_1LE0LF_0RD0RG_1LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_0LA1RD_1RE0RF_0LD0LG_1RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_14762_12 : ~halts (TM_from_str "1RB0RD_1LC0RC_0RA1LD_1LE0LF_0RD1RG_1LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_0LA1RD_1RE0RF_0LD1LG_1RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14762_13 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RA1RD_0LF1LE_---0LC_0RG1LF_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_14762_14 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RG1LD_0LE1RE_0RF0LB_1LB1RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_1LG1RD_0RE1LE_0LF0RB_1RB1LA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.
