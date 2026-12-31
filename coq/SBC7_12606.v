(* SBC7_12606.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12606) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_12606_00 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RB_1LE0RA_0LF0LA_1RB0LA_0LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12606_01 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD0RF_1LE1LG_0LB0RG_0LD---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12606_02 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD1RD_0LA1RE_0LC1LB_0LF1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RF_1RD1LD_0RA1LE_0RC1RB_0RF1RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12606_03 : ~halts (TM_from_str "1RB0LG_1RC0RC_1RD0LE_1LC0RF_0LA1RD_1LA0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12606_04 : ~halts (TM_from_str "1RB0LG_1RC0RG_0RD1RC_1LD1LE_---1RF_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LG_0LD1LC_1RD1RE_---1LF_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_12606_05 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RB_1LF0LE_1LD0RC_0RB1LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B C [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12606_06 : ~halts (TM_from_str "1RB0RA_0LC1RC_0LF0RD_1RE1LC_0RC0RA_1LD0LG_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_12606_07 : ~halts (TM_from_str "1RB0RA_0RC---_1RD0LE_0RE0LG_1RF1RB_1LD0LA_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12606_08 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD0RE_1RE0LB_1RF---_1LD0LA_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_12606_09 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LC1RD_1RG1LE_0LF1RF_0LD0RE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12606_10 : ~halts (TM_from_str "1RB0RA_0RC1LG_1LD1RE_0LE---_1RF0LB_0RC0RD_0LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12606_11 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LC1LD_0LA0LE_1LF0LF_1RG1LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RC1RD_0RA0RE_1RF0RF_1LG1RD_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12606_12 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE0LC_1LG1LF_0LA0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE0RC_1RG1RF_0RA0RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12606_13 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LG_0LE---_1LA1RF_1LC0LC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RG_0RE---_1RA1LF_1RC0RC_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12606_14 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RA0LD_1LB0RC_0LF0LC_1LD0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_1LA0RD_1RB0LC_0RF0RC_1RD0RG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
