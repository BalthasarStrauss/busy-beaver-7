(* SBC7_14606.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14606) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14606_00 : ~halts (TM_from_str "1RB0RC_0LA0RG_0LD---_1RE0LG_0RF1RE_1LC1RA_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14606_01 : ~halts (TM_from_str "1RB0RC_0LA0RG_0LD---_1RE0LG_0RF1RG_1LC1RA_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14606_02 : ~halts (TM_from_str "1RB0RC_0LA0RG_0LD1RF_1RE0LG_1LC1RA_---0RE_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14606_03 : ~halts (TM_from_str "1RB0RC_0LA0RG_1LD---_0LE0LF_1RC0LB_1RA0RD_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14606_04 : ~halts (TM_from_str "1RB0RC_0LA0RG_1LD---_0LE0LF_1RC0LB_1RA1RC_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14606_05 : ~halts (TM_from_str "1RB0RC_0LA0RG_1LD---_1LE0RA_1RF1LF_0RA0LG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14606_06 : ~halts (TM_from_str "1RB0RC_0LA0RG_1LD1LC_0RE1RF_0RB0LF_1LA0RE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14606_07 : ~halts (TM_from_str "1RB0RC_0LA1LA_1LD0RD_0LE0RF_1RA1LC_0LE0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RA_1RD0LD_0RE0LF_1LA1RC_0RE0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14606_08 : ~halts (TM_from_str "1RB0RC_0LA1LA_1LD1RG_0LE---_0LF0LD_1RG1LB_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RA_1RD1LG_0RE---_0RF0RD_1LG1RB_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E A [1] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14606_09 : ~halts (TM_from_str "1RB0RC_0LA1LB_0LD0RE_0RE0LG_1RF0LC_1LD0RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RB_0RD0LE_0LE0RG_1LF0RC_1RD0LB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14606_10 : ~halts (TM_from_str "1RB0RC_0LA1LB_0LD1RB_0RE0LG_1RF0LC_1LD0RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RB_0RD1LB_0LE0RG_1LF0RC_1RD0LB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14606_11 : ~halts (TM_from_str "1RB0RC_0LA1LB_1RD0LB_1LE0RG_1LC0LF_0LE---_0RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RB_1LD0RB_1RE0LG_1RC0RF_0RE---_0LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14606_12 : ~halts (TM_from_str "1RB0RC_0LA1LB_1RD0LG_1LE0RB_0RB0LF_1LC---_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RB_1LD0RG_1RE0LB_0LB0RF_1RC---_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14606_13 : ~halts (TM_from_str "1RB0RC_0LA1LB_1RD0LG_1LE0RB_0RB0LF_1LC---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RB_1LD0RG_1RE0LB_0LB0RF_1RC---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14606_14 : ~halts (TM_from_str "1RB0RC_0LA1LB_1RD0LG_1LE0RB_0RB0LF_1LC---_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RB_1LD0RG_1RE0LB_0LB0RF_1RC---_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
