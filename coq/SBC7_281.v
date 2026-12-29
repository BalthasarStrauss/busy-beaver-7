(* SBC7_281.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 281) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_281_00 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE0LG_0RF0LB_1LB0RB_1LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE0RG_0LF0RB_1RB0LB_1RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_281_01 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE1LG_0RF0LB_1LB0RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE1RG_0LF0RB_1RB0LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_281_02 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE1LG_0RF0LB_1LB0RB_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE1RG_0LF0RB_1RB0LB_1RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_281_03 : ~halts (TM_from_str "1RB---_0LC1RE_1RF1LD_0LE0LG_0RF0LB_1LB0RB_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LF1RD_0RE0RG_0LF0RB_1RB0LB_1RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_281_04 : ~halts (TM_from_str "1RB---_0LC1RE_1RF1LD_0LE0LG_0RF0LB_1LB0RB_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LF1RD_0RE0RG_0LF0RB_1RB0LB_1RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_281_05 : ~halts (TM_from_str "1RB---_0LC1RE_1RF1LD_0LE0RF_0LC0RG_0RA0RB_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LF1RD_0RE0LF_0RC0LG_0LA0LB_1RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_281_06 : ~halts (TM_from_str "1RB---_0LC1RE_1RF1LD_0LE1LG_0RF0LB_1LB0RB_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LF1RD_0RE1RG_0LF0RB_1RB0LB_1RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_281_07 : ~halts (TM_from_str "1RB---_0LC1RF_0LF0LD_0LE1LD_1RA1RF_1RC0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_281_08 : ~halts (TM_from_str "1RB---_0LC1RF_1LA0LD_0LE1LC_1LC0RG_1RE1RF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_281_09 : ~halts (TM_from_str "1RB---_0LC1RF_1RA1LD_0LE0LE_1LB0RA_0RG0RE_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_281_10 : ~halts (TM_from_str "1RB---_0LC1RF_1RA1LD_0LE0RB_1RD1LB_0RD0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_281_11 : ~halts (TM_from_str "1RB---_0LC1RF_1RA1LD_0LE1LF_1LB1RC_0RG0RE_0RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_281_12 : ~halts (TM_from_str "1RB---_0LC1RF_1RA1LD_0LE1LF_1LB1RC_0RG0RE_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_281_13 : ~halts (TM_from_str "1RB---_0LC1RF_1RD1LB_0RE1LG_1RF1RC_1RA0LC_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_281_14 : ~halts (TM_from_str "1RB---_0LC1RF_1RD1LB_0RE1LG_1RF1RC_1RA0LC_0RG0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
