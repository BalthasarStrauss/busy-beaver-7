(* SBC7_049.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 49) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_049_00 : ~halts (TM_from_str "1RB---_0LC0RG_1LD0RD_1RE0LF_1LE1LF_0LG1RB_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RD0LD_1LE0RF_1RE1RF_0RG1LB_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_049_01 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1LC_1RE0LB_0RA0RF_0RG0LF_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RD1RC_1LE0RB_0LA0LF_0LG0RF_1LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_049_02 : ~halts (TM_from_str "1RB---_0LC0RG_1RA1RD_1LE0LD_1RF0LD_0LC0RA_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_049_03 : ~halts (TM_from_str "1RB---_0LC0RG_1RA1RD_1LE0LF_1RF0LD_0LC0RA_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_049_04 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0LD_0RE0LG_1LB1RF_0RB1RA_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_049_05 : ~halts (TM_from_str "1RB---_0LC0RG_1RD1LB_0RE---_1LB1RF_0RB1RG_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_049_06 : ~halts (TM_from_str "1RB---_0LC0RG_1RD1LC_1RE0RB_1RF0RD_1RG1LB_0LF0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D B (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_049_07 : ~halts (TM_from_str "1RB---_0LC1LB_1RC1RD_0RE0RG_1RF0LF_1LB0RA_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_049_08 : ~halts (TM_from_str "1RB---_0LC1LB_1RD1LB_0RE0LG_1RA1RF_0RG0LE_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_049_09 : ~halts (TM_from_str "1RB---_0LC1LB_1RD1LB_0RE0RA_1RF0LD_0RG1RD_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_049_10 : ~halts (TM_from_str "1RB---_0LC1LC_0LG0RD_1LE0RE_0LF1LA_1RG1LC_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RC_0RG0LD_1RE0LE_0RF1RA_1LG1RC_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_049_11 : ~halts (TM_from_str "1RB---_0LC1LC_0RF1RD_1LE0RF_1RG1LC_0RG0LD_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_049_12 : ~halts (TM_from_str "1RB---_0LC1LD_0LF1LA_0LG0RE_1LC0RC_1RG1LD_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0RF1RA_0RG0LE_1RC0LC_1LG1RD_0LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_049_13 : ~halts (TM_from_str "1RB---_0LC1LD_0RD0LB_0LE0RF_1RF0LF_0RG1RA_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_049_14 : ~halts (TM_from_str "1RB---_0LC1LD_1LG0LD_0LE0RF_1RF1LA_0RG1LB_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_1RG0RD_0RE0LF_1LF1RA_0LG1RB_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
