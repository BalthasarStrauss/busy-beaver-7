(* SBC7_12831.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12831) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_12831_00 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RG_0LE0RB_1RA0LF_1LD0LC_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12831_01 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0RE_1RE0LE_0RF0LF_1LG1RB_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_12831_02 : ~halts (TM_from_str "1RB---_0RC0RC_0RD1LA_1RE1RF_0LF0RA_1LG1RF_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12831_03 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0RF_1LE0LB_1LF0LA_0RE0LG_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RA0LF_1RE0RB_1RF0RA_0LE0RG_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12831_04 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0RG_1LE1RF_0LF---_0RC0LG_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12831_05 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0LG_0RE0LE_1RF1LA_1LC0RD_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RD0RG_0LE0RE_1LF1RA_1RC0LD_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12831_06 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1LF_0LE1RG_1RA0LC_1RD0LE_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12831_07 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1LF_0LE1RG_1RA0LC_1RD0RF_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12831_08 : ~halts (TM_from_str "1RB---_0RC0RE_0RD0LA_1LE1LB_1LF0LF_1LG1LC_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_0LD0RA_1RE1RB_1RF0RF_1RG1RC_0LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12831_09 : ~halts (TM_from_str "1RB---_0RC0RE_0RD0RB_0LE1RA_1LD0LF_1RB0LG_0LF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12831_10 : ~halts (TM_from_str "1RB---_0RC0RE_0RD0RB_0LE1RA_1LD0LF_1RB0LG_1RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_12831_11 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RA_1RE0LG_0RA1RF_1RC0LG_1LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A E [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12831_12 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1LA_0RE0LG_1LB0RG_1LC1RD_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12831_13 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1RA_1LE1RD_1RC0LD_1RB1RG_1LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12831_14 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1RG_0RE1LD_1LF1RF_0LG0RA_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
