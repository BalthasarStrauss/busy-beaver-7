(* SBC7_814.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 814) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_814_00 : ~halts (TM_from_str "1RB---_1LC1LF_0LA0LD_0RE0LG_0RF1LC_1LG1RE_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RA0RD_0LE0RG_0LF1RC_1RG1LE_0RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_814_01 : ~halts (TM_from_str "1RB---_1LC1LF_0LA0LD_0RE0LG_0RF1LC_1LG1RE_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RA0RD_0LE0RG_0LF1RC_1RG1LE_0RB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_814_02 : ~halts (TM_from_str "1RB---_1LC1LF_0LA0RD_0LB1LE_0RF0RD_1LG1RE_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RA0LD_0RB1RE_0LF0LD_1RG1LE_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_814_03 : ~halts (TM_from_str "1RB---_1LC1LF_0LA0RD_0LB1RE_0RF0RD_1LG1RE_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RA0LD_0RB1LE_0LF0LD_1RG1LE_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_814_04 : ~halts (TM_from_str "1RB---_1LC1LF_0LA0RD_0RE1RD_1LE1LB_0LD0LG_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RA0LD_0LE1LD_1RE1RB_0RD0RG_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_814_05 : ~halts (TM_from_str "1RB---_1LC1LF_0LA0RD_0RE1RD_1LE1LB_0LE0LG_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RA0LD_0LE1LD_1RE1RB_0RE0RG_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_814_06 : ~halts (TM_from_str "1RB---_1LC1LF_0LA0RD_0RE1RD_1LE1LB_0LE0LG_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RA0LD_0LE1LD_1RE1RB_0RE0RG_1LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_814_07 : ~halts (TM_from_str "1RB---_1LC1LF_0LA0RD_0RE1RD_1LE1LB_0RE0LG_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RA0LD_0LE1LD_1RE1RB_0LE0RG_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_814_08 : ~halts (TM_from_str "1RB---_1LC1LF_0LA0RD_1LA1RE_0RD0LG_0LE0LB_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RA0LD_1RA1LE_0LD0RG_0RE0RB_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_814_09 : ~halts (TM_from_str "1RB---_1LC1LF_0LA0RD_1LE1RD_1LB1RC_0LB0LG_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RA0LD_1RE1LD_1RB1LC_0RB0RG_1RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_814_10 : ~halts (TM_from_str "1RB---_1LC1LF_0LA0RD_1LE1RD_1LB1RC_0LB0LG_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RA0LD_1RE1LD_1RB1LC_0RB0RG_1LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_814_11 : ~halts (TM_from_str "1RB---_1LC1LF_0LD0RC_1RE1LG_0RF0LC_1LC0RC_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RD0LC_1LE1RG_0LF0RC_1RC0LC_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_814_12 : ~halts (TM_from_str "1RB---_1LC1LF_0LE0RD_0RB0LD_1RD0LD_0RF1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_814_13 : ~halts (TM_from_str "1RB---_1LC1LF_0LE0RD_0RB1LC_1RD0LD_0RF1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_814_14 : ~halts (TM_from_str "1RB---_1LC1LF_0LF0RD_1RE0LE_0RB0LC_1RE1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RF0LD_1LE0RE_0LB0RC_1LE1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
