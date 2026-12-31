(* SBC7_13018.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13018) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_13018_00 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RE_0LE1LB_1RA0LF_1RC1LD_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13018_01 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RE_0LE1LD_0RF0LB_0LA0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13018_02 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RE_0LE1RD_0RF0LB_0LA0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13018_03 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RF_1LE0RB_0RG1RF_0RD0LB_0LF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=010011 d1a=- *)
Lemma sbc7_13018_04 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RF_1LE1LE_0LF1LB_1LA0LD_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F G [1] [0] [0;0;1] [0] [0;1;1;1;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=010110 d1a=11 *)
Lemma sbc7_13018_05 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RE_0LE0RF_1RA1LF_0LD0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C B [0] [0] [1;0;0] [0] [0;1;1;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13018_06 : ~halts (TM_from_str "1RB---_1LB0LC_0LD0RD_1RE1LF_0RF0LB_1LG0RG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_0RD0LD_1LE1RF_0LF0RB_1RG0LG_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13018_07 : ~halts (TM_from_str "1RB---_1LB0LC_0LD1LF_0LE0RF_0RF1LA_1RG0LD_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_0RD1RF_0RE0LF_0LF1RA_1LG0RD_1RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13018_08 : ~halts (TM_from_str "1RB---_1LB0LC_0LD1LF_0LE0RG_1RA1LA_1RD0RG_0RC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_0RD1RF_0RE0LG_1LA1RA_1LD0LG_0LC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13018_09 : ~halts (TM_from_str "1RB---_1LB0LC_0LD1LF_0LE0RG_1RA1LA_1RG0LG_0RC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_0RD1RF_0RE0LG_1LA1RA_1LG0RG_0LC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13018_10 : ~halts (TM_from_str "1RB---_1LB0LC_0LD1RD_1RE0LE_0RF0LG_0LG0RF_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_13018_11 : ~halts (TM_from_str "1RB---_1LB0LC_1LD1RF_1LE0LC_1RF0RC_0RD0RG_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D A [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13018_12 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1RF_0LE0RA_1LC1LC_0RG1LB_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13018_13 : ~halts (TM_from_str "1RB---_1LB0RC_0LE1RD_1LE1RB_0RG0LF_1LG1LA_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_0RE1LD_1RE1LB_0LG0RF_1RG1RA_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13018_14 : ~halts (TM_from_str "1RB---_1LB0RC_0RD1LD_0LE0RA_0LF0RF_1RG1RA_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
