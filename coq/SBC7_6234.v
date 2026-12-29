(* SBC7_6234.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6234) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_6234_00 : ~halts (TM_from_str "1RB0RF_1LC---_1RA1LD_0LE0LB_1LC1RG_0RE1RE_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6234_01 : ~halts (TM_from_str "1RB0RF_1LC---_1RA1LD_0LE0LB_1LC1RG_1RE1RE_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6234_02 : ~halts (TM_from_str "1RB0RF_1LC---_1RA1LD_1LE1LF_1RA0LG_0RC0LF_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1LA1RD_1RE1RF_1LA0RG_0LC0RF_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6234_03 : ~halts (TM_from_str "1RB0RF_1LC---_1RA1LD_1LE1LF_1RA0LG_0RC0LF_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1LA1RD_1RE1RF_1LA0RG_0LC0RF_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6234_04 : ~halts (TM_from_str "1RB0RF_1LC---_1RA1RD_1LC0LE_0LB1LF_1LG0RG_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1LA1LD_1RC0RE_0RB1RF_1RG0LG_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6234_05 : ~halts (TM_from_str "1RB0RF_1LC---_1RA1RD_1RG1LE_0LD1RA_0LE0RG_0RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6234_06 : ~halts (TM_from_str "1RB0RF_1LC---_1RA1RD_1RG1LE_0LD1RA_0LE0RG_0RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6234_07 : ~halts (TM_from_str "1RB0RF_1LC---_1RA1RD_1RG1LE_0LD1RA_0LE0RG_0RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6234_08 : ~halts (TM_from_str "1RB0RF_1LC---_1RB0LD_1RE1LD_1RF1LC_1RC1RG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_6234_09 : ~halts (TM_from_str "1RB0RF_1LC---_1RC0LD_0LE1RB_1LF0RD_0RG0LB_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1LC0RD_0RE1LB_1RF0LD_0LG0RB_1LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_6234_10 : ~halts (TM_from_str "1RB0RF_1LC---_1RC0LD_0LE1RB_1LF0RF_0RG0LB_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1LC0RD_0RE1LB_1RF0LF_0LG0RB_1LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_6234_11 : ~halts (TM_from_str "1RB0RF_1LC---_1RC0LD_0LE1RB_1LF1LG_0RG0LB_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1LC0RD_0RE1LB_1RF1RG_0LG0RB_1LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6234_12 : ~halts (TM_from_str "1RB0RF_1LC---_1RD0LB_1RE1LD_0RA1RF_0LG0RE_0LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6234_13 : ~halts (TM_from_str "1RB0RF_1LC---_1RD0LD_0RE0LD_1LF1RG_0LC0RD_1LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6234_14 : ~halts (TM_from_str "1RB0RF_1LC---_1RD0LD_0RE1RF_1LF1RG_0LC0RD_1LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
