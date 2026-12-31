(* SBC7_19729.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19729) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19729_00 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD0RB_0RE1LC_1LF0LB_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD0LB_0LE1RC_1RF0RB_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19729_01 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD0RB_0RE1LC_1LF0LG_0LA0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD0LB_0LE1RC_1RF0RG_0RA0RF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19729_02 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD0RB_0RE1LC_1LF1RD_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD0LB_0LE1RC_1RF1LD_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19729_03 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD1RA_1RE1LF_0LA0LF_0RC0LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19729_04 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD---_1LA0LC_1LF0RD_1RG0RA_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19729_05 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD---_1LA0LD_1LF1RD_1RG0RA_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19729_06 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD0LC_1LA---_1LF0RC_1RG0RA_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19729_07 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD0LC_1LA---_1LF0RC_1RG1LF_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19729_08 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD0LC_1LA---_1RF0RC_1RG1LF_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19729_09 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD0RF_0RE0LF_1LF0LB_0LA1RB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_0RD0LF_0LE0RF_1RF0RB_0RA1LB_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19729_10 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD1RC_0RE1LE_1LF0RB_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_0RD1LC_0LE1RE_1RF0LB_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19729_11 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD---_0RE0RA_0LF0LD_1LA1RD_1RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19729_12 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD---_0RE0RA_1RA0LF_1LA1RD_1RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19729_13 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0LC_0LA1RB_0LF1LD_1LA0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0RC_0RA1LB_0RF1RD_1RA0RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D E [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19729_14 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RA_1LA1LE_1LF---_0LC0RC_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LA_1RA1RE_1RF---_0RC0LC_0RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E C [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
