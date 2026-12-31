(* SBC7_14650.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14650) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=100111 d1=101001 d1a=1 *)
Lemma sbc7_14650_00 : ~halts (TM_from_str "1RB0RC_1LB1LC_1RA1RD_0LA1LE_0LG0LF_0LD0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB1RC_1LA1LD_0RA1RE_0RG0RF_0RD0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C C A [0] [1] [1;0;0] [1] [1;0;0;1;1;1] [1;0;1;0;0;1] [1;0;0;1;0;0] [1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001111 d1=010011 d1a=- *)
Lemma sbc7_14650_01 : ~halts (TM_from_str "1RB0RC_1LB1LC_1RA1RD_0LA1LE_0LG0LF_0LD0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB1RC_1LA1LD_0RA1RE_0RG0RF_0RD0LC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A D [1] [0] [0;1;0] [0] [0;0;1;1;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001111 d1=010011 d1a=- *)
Lemma sbc7_14650_02 : ~halts (TM_from_str "1RB0RC_1LB1LC_1RA1RD_0LA1LE_0LG0LF_0LD1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB1RC_1LA1LD_0RA1RE_0RG0RF_0RD1LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A D [1] [0] [0;1;0] [0] [0;0;1;1;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001111 d1=010011 d1a=- *)
Lemma sbc7_14650_03 : ~halts (TM_from_str "1RB0RC_1LB1LC_1RA1RD_0LA1LE_0LG0LF_0LD1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB1RC_1LA1LD_0RA1RE_0RG0RF_0RD1LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A D [1] [0] [0;1;0] [0] [0;0;1;1;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14650_04 : ~halts (TM_from_str "1RB0RC_1LB1RA_1LD0RD_0LE0RF_1RB1LC_0LE0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB1LA_1RD0LD_0RE0LF_1LB1RC_0RE0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14650_05 : ~halts (TM_from_str "1RB0RC_1LB1RA_1LD1RF_1LE0RA_1RB0LE_1RG0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C D [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14650_06 : ~halts (TM_from_str "1RB0RC_1LC---_0LA0RD_1LG1RE_1LF1RA_1RE0LD_1RG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14650_07 : ~halts (TM_from_str "1RB0RC_1LC---_0LE0LD_1LC1LA_1LF0RG_0RE1LB_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0RE0RD_1RC1RA_1RF0LG_0LE1RB_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14650_08 : ~halts (TM_from_str "1RB0RC_1LC---_0LE0LD_1LC1LA_1LF0RG_0RE1LD_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0RE0RD_1RC1RA_1RF0LG_0LE1RD_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14650_09 : ~halts (TM_from_str "1RB0RC_1LC---_0LF0RD_0RE0LE_1LC1RG_1RD1LC_1LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14650_10 : ~halts (TM_from_str "1RB0RC_1LC---_0RD0RD_1RG1RE_1LF0LA_0LD0LE_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10010 d1=01110 d1a=011 *)
Lemma sbc7_14650_11 : ~halts (TM_from_str "1RB0RC_1LC---_0RD1LD_0LE0LE_1RF0LG_0RA1LE_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0LD1RD_0RE0RE_1LF0RG_0LA1RE_1RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [0] [0] [0] [1;0;0;1;0] [0;1;1;1;0] [0;0;1;1;1] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14650_12 : ~halts (TM_from_str "1RB0RC_1LC---_0RE0LD_1RE0LE_0RF0LA_1RG1RD_0LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14650_13 : ~halts (TM_from_str "1RB0RC_1LC---_0RE0LD_1RE0LE_0RF0LA_1RG1RD_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14650_14 : ~halts (TM_from_str "1RB0RC_1LC---_0RE0LD_1RE0LE_0RF0RG_0LA1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
