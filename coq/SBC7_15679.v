(* SBC7_15679.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15679) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_15679_00 : ~halts (TM_from_str "1RB1LD_0LC1RF_1LA1RD_1RC0LE_0LC0RB_1RG---_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G E [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15679_01 : ~halts (TM_from_str "1RB1LD_0LC1RF_1LG1LD_0LE0RD_1RF0LB_1RC---_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LF_1RG1RD_0RE0LD_1LF0RB_1LC---_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15679_02 : ~halts (TM_from_str "1RB1LD_0LC1RF_1RB1RD_1LE0LA_---1LC_0RG1RB_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F C [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15679_03 : ~halts (TM_from_str "1RB1LD_0LC1RF_1RE1LD_1LB0RB_0RD0LG_0LD0LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LF_1LE1RD_1RB0LB_0LD0RG_0RD0RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15679_04 : ~halts (TM_from_str "1RB1LD_0LC1RF_1RE1LD_1LB0RB_0RD0LG_0RC0LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LF_1LE1RD_1RB0LB_0LD0RG_0LC0RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15679_05 : ~halts (TM_from_str "1RB1LD_0LC1RG_0LF0RD_1RE1LB_1LC0RA_1LD0LC_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LG_0RF0LD_1LE1RB_1RC0LA_1RD0RC_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15679_06 : ~halts (TM_from_str "1RB1LD_0LC1RG_0LF0RD_1RE1LB_1LF0RA_1LD0LC_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LG_0RF0LD_1LE1RB_1RF0LA_1RD0RC_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15679_07 : ~halts (TM_from_str "1RB1LD_0LC1RG_0RD1RC_1LE0RE_0LA0LF_0RA0LE_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LG_0LD1LC_1RE0LE_0RA0RF_0LA0RE_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0100 d1=0110 d1a=011 *)
Lemma sbc7_15679_08 : ~halts (TM_from_str "1RB1LD_0LC1RG_1RD0RB_1LE0RC_1LF0LD_0RF1LA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C D [1] [0] [1] [0] [0;1;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15679_09 : ~halts (TM_from_str "1RB1LD_0RC---_0LC1RD_0RE1RF_1LF1LE_0LA0LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0RC1LD_0LE1LF_1RF1RE_0RA0RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_15679_10 : ~halts (TM_from_str "1RB1LD_0RC---_0LD1RC_0LA1RE_0RF1LE_1RA1RG_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15679_11 : ~halts (TM_from_str "1RB1LD_0RC---_0LD1RG_0RE1LB_1LD1LF_0LA0RB_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15679_12 : ~halts (TM_from_str "1RB1LD_0RC---_0LD1RG_0RE1LB_1LD1LF_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15679_13 : ~halts (TM_from_str "1RB1LD_0RC---_0LD1RG_0RE1LB_1LF0LD_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15679_14 : ~halts (TM_from_str "1RB1LD_0RC---_0RD---_1LE0RF_0LF0LA_1RG0RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD---_1RE0LF_0RF0RA_1LG0LF_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
