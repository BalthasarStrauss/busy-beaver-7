(* SBC7_13183.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13183) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13183_00 : ~halts (TM_from_str "1RB---_0LC0LG_0RE1LD_0LB1LA_0RF1RB_1LB1RE_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0LE1RD_0RB1RA_0LF1LB_1RB1LE_0RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G D [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13183_01 : ~halts (TM_from_str "1RB---_0LC0LG_0RF0LD_0LE1LC_1RC1LB_1LD0RD_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0LF0RD_0RE1RC_1LC1RB_1RD0LD_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13183_02 : ~halts (TM_from_str "1RB---_0LC0LG_1LF0RD_1RE1LG_1RC0RE_0LA0LD_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13183_03 : ~halts (TM_from_str "1RB---_0LC0LG_1RE1LD_0LE1LE_0RF1LA_1LB0RB_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LE1RD_0RE1RE_0LF1RA_1RB0LB_0LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_13183_04 : ~halts (TM_from_str "1RB---_0LC0RA_0LF0RD_0RE0LG_1LB1RF_1RA0LD_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;1;1;1;0;0] [1;1;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13183_05 : ~halts (TM_from_str "1RB---_0LC0RD_0RF1LD_1LE1LC_0LC1RF_1LA0LG_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_0LF1RD_1RE1RC_0RC1LF_1RA0RG_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13183_06 : ~halts (TM_from_str "1RB---_0LC0RD_1LD0LB_0RE1LG_0RF1LE_1LG1LA_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RD0RB_0LE1RG_0LF1RE_1RG1RA_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13183_07 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE0RG_1LB1RF_0RB1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13183_08 : ~halts (TM_from_str "1RB---_0LC0RD_1RD1LB_0RE0LA_1LG1RF_0RB1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_13183_09 : ~halts (TM_from_str "1RB---_0LC0RE_0LF1RD_1LB1RF_1RB0RD_1RA0LG_0LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;1;1;1;0;0] [1;1;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13183_10 : ~halts (TM_from_str "1RB---_0LC0RE_0RA1RD_1LE1RC_1RG0LF_1LE0LD_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13183_11 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1RC_1RG0LE_0RF0LC_0LD1RA_0LF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13183_12 : ~halts (TM_from_str "1RB---_0LC0RE_1RB0LD_0LE1RG_1RF0RG_1RA0LF_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13183_13 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1LD_0LC1RE_0RF0LE_1LB1RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_13183_14 : ~halts (TM_from_str "1RB---_0LC0RF_0LG0RD_1RE0LC_1RF0RA_1LC1RE_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0RG0LD_1LE0RC_1LF0LA_1RC1LE_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
