(* SBC7_12662.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12662) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12662_00 : ~halts (TM_from_str "1RB---_1LC0LE_1RG1LD_0RE0RC_0LC0LF_1LB0RC_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1LG1RD_0LE0LC_0RC0RF_1RB0LC_1LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_12662_01 : ~halts (TM_from_str "1RB---_1LC0LF_0LF0LD_1RE1LG_1RB0RA_0RD1RF_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12662_02 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_1RE0LE_1RB1LF_0RD0RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12662_03 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_1RE1LG_1RB0LF_0LD0RC_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LE0RD_1LE1RG_1LB0RF_0RD0LC_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12662_04 : ~halts (TM_from_str "1RB---_1LC0LF_1RE1RD_0RA0RC_1LF1RC_0LG0RG_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [1;0;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12662_05 : ~halts (TM_from_str "1RB---_1LC0LF_1RG1LD_0RE1RB_0RG0LF_0RG1RD_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12662_06 : ~halts (TM_from_str "1RB---_1LC0LF_1RG1LD_0RE1RE_0RG0LF_0RG1RD_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12662_07 : ~halts (TM_from_str "1RB---_1LC0LG_0LD0RC_1RE1LF_0RB0LC_0LE1LA_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0RD0LC_1LE1RF_0LB0RC_0RE1RA_1LB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12662_08 : ~halts (TM_from_str "1RB---_1LC0LG_0RF0LD_1LE1RG_1RF0LD_0LD0RA_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12662_09 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LB0RC_0RA0RF_0LF0RC_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_1RB0LC_0LA0LF_0RF0LC_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_12662_10 : ~halts (TM_from_str "1RB---_1LC0RA_0LF0LD_1RE0RB_0RD1LG_0LE0LC_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0RF0RD_1LE0LB_0LD1RG_0RE0RC_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F C [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_12662_11 : ~halts (TM_from_str "1RB---_1LC0RA_1RA1RD_0LF0RE_1LD0RC_1LG0LF_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12662_12 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LA_0RE1LG_1LF0LC_0RF1RB_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RD1RA_0LE1RG_1RF0RC_0LF1LB_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12662_13 : ~halts (TM_from_str "1RB---_1LC0RC_0LE1LD_0RB0LG_1RD1LF_1RC0LA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE1RD_0LB0RG_1LD1RF_1LC0RA_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12662_14 : ~halts (TM_from_str "1RB---_1LC0RC_0RD0LC_0LE0RA_0LF0LG_1RG1RD_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
