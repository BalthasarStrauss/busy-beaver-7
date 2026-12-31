(* SBC7_12953.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12953) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_12953_00 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RA_1RE0LC_1RF0LG_1LB0RB_0LF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C B [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_12953_01 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0LB_1RE0LF_1LB1RC_1LE0LG_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_1RD0RB_1LE0RF_1RB1LC_1RE0RG_1RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G F [0] [0] [1;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101110 d1=110110 d1a=11 *)
Lemma sbc7_12953_02 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE0RD_0LF1LC_1RA0LG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [1;0;0] [0] [1;0;1;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_12953_03 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE1RG_0LF0LF_1RG1LD_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12953_04 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LB_0RE0RA_0LF0LF_1LG1LB_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12953_05 : ~halts (TM_from_str "1RB---_0RC0RC_1LD1LF_0LE0LD_0LG0LF_0RG1LC_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LC_1RD1RF_0RE0RD_0RG0RF_0LG1RC_1LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_12953_06 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0RG_1LE0LD_1LF1LD_1RB1LC_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LC_1LD0LG_1RE0RD_1RF1RD_1LB1RC_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_12953_07 : ~halts (TM_from_str "1RB---_0RC0RD_0LD1LC_1LE1RG_1LF0LE_1RB0RC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_0RD1RC_1RE1LG_1RF0RE_1LB0LC_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=0010 d1a=1 *)
Lemma sbc7_12953_08 : ~halts (TM_from_str "1RB---_0RC0RD_0LD1RF_1LE0LA_0LF0LE_0RG1LD_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_0RD1LF_1RE0RA_0RF0RE_0LG1RD_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G F E [0] [0] [1;0] [0] [0;1;1;0] [0;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12953_09 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0LG_1LE1LB_0LF1RC_0RC1LD_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RA0RG_1RE1RB_0RF1LC_0LC1RD_0LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=101 d1a=101 *)
Lemma sbc7_12953_10 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0RA_1RE1LE_0LC1RF_1RC0LG_1LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G C B [0] [0] [0] [0] [1;0;0] [1;0;1] [1;0;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_12953_11 : ~halts (TM_from_str "1RB---_0RC0RD_1RD1LF_0RE0LG_1LB1RA_0LC0RD_1RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12953_12 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LB_0LE1RD_1RG0RF_1LC1RB_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12953_13 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1RB_0LE1RA_1LF0LB_0LG1RB_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D C [0] [0] [1;0;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_12953_14 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1RB_1LA0RG_1LF1RG_1LD1LC_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B C [1] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.
