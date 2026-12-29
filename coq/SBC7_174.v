(* SBC7_174.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 174) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_174_00 : ~halts (TM_from_str "1RB---_0LC0LD_1LD1LA_0LE0RE_1RF1LG_0RC0LD_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1RD1RA_0RE0LE_1LF1RG_0LC0RD_0RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_174_01 : ~halts (TM_from_str "1RB---_0LC0LD_1LD1LB_1RC1RE_1LC0RF_1LG0RD_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1RD1RB_1LC1LE_1RC0LF_1RG0LD_0RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_174_02 : ~halts (TM_from_str "1RB---_0LC0LD_1LE0LD_1RA1LC_1RF1RE_0RG0LE_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_174_03 : ~halts (TM_from_str "1RB---_0LC0LD_1LE0LD_1RA1LC_1RF1RE_0RG0LG_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_174_04 : ~halts (TM_from_str "1RB---_0LC0LD_1LE1RD_0RB0RE_1RF1LB_0RA0RG_1RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_174_05 : ~halts (TM_from_str "1RB---_0LC0LD_1LF1LA_0RF0LE_1RD1LB_1LG0RG_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1RF1RA_0LF0RE_1LD1RB_1RG0LG_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_174_06 : ~halts (TM_from_str "1RB---_0LC0LD_1LF1LA_1RF0LE_1LB0RD_1RE0RG_0RE1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_174_07 : ~halts (TM_from_str "1RB---_0LC0LD_1LF1RD_0LE1LG_0LF0RE_0RG1LA_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1RF1LD_0RE1RG_0RF0LE_0LG1RA_1LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_174_08 : ~halts (TM_from_str "1RB---_0LC0LD_1LG1LA_0LG0RE_1RF1LC_0RC0LD_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1RG1RA_0RG0LE_1LF1RC_0LC0RD_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_174_09 : ~halts (TM_from_str "1RB---_0LC0LD_1LG1LA_0LG0RE_1RF1LC_0RC0LD_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1RG1RA_0RG0LE_1LF1RC_0LC0RD_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_174_10 : ~halts (TM_from_str "1RB---_0LC0LD_1LG1RD_0LE1LF_0LG0RF_1RC0LE_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1RG1LD_0RE1RF_0RG0LF_1LC0RE_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_174_11 : ~halts (TM_from_str "1RB---_0LC0LD_1RC1LB_0RG1RE_0RF0LA_1RG1RD_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_174_12 : ~halts (TM_from_str "1RB---_0LC0LD_1RD0RC_0RE0LF_1LF0LA_0LG1RB_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1LD0LC_0LE0RF_1RF0RA_0RG1LB_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_174_13 : ~halts (TM_from_str "1RB---_0LC0LD_1RD1LA_0RG0LE_0LF0RC_0RB1LG_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1LD1RA_0LG0RE_0RF0LC_0LB1RG_1RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_174_14 : ~halts (TM_from_str "1RB---_0LC0LD_1RE1LA_1LG0RE_0RF0RB_1RD1LB_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1LE1RA_1RG0LE_0LF0LB_1LD1RB_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
