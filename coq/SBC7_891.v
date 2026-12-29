(* SBC7_891.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 891) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_891_00 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_0LF0RC_0LD0LG_1RA1LB_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RE0LD_0RF0LC_0RD0RG_1LA1RB_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1;0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_891_01 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_1LF0LB_1RF0RD_0RF0RB_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110110 d1=111110 d1a=- *)
Lemma sbc7_891_02 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_1RF0LB_1LD0LC_0RA0RG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RE0LD_1LF0RB_1RD0RC_0LA0LG_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;0] [1;1;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_891_03 : ~halts (TM_from_str "1RB---_1LC1RG_1LE1LD_1LE0RE_0LF0LC_1LA0RA_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RE1RD_1RE0LE_0RF0RC_1RA0LA_0RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_891_04 : ~halts (TM_from_str "1RB---_1LC1RG_1LF0LD_0LE1LC_0RC1LC_1RB1RF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_891_05 : ~halts (TM_from_str "1RB---_1LC1RG_1LF0LD_0LE1RD_0RC1LC_1RB1RF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_891_06 : ~halts (TM_from_str "1RB---_1LC1RG_1LF0LD_0LE1RD_1RC1LC_1RB1RF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_891_07 : ~halts (TM_from_str "1RB---_1LC1RG_1LF0LD_0RE1LA_0LC1RB_1LA0LE_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RF0RD_0LE1RA_0RC1LB_1RA0RE_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_891_08 : ~halts (TM_from_str "1RB---_1LC1RG_1LF0LD_0RE1LF_0LC0LB_1RB1LE_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RF0RD_0LE1RF_0RC0RB_1LB1RE_0LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G F C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_891_09 : ~halts (TM_from_str "1RB---_1LC1RG_1LF0LD_1LE1LC_1RE1RC_1RB1RF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_891_10 : ~halts (TM_from_str "1RB---_1LC1RG_1LF0LD_1LE1LC_1RF1RC_1RB1RF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_891_11 : ~halts (TM_from_str "1RB---_1LC1RG_1LF0RD_0RB0LE_1LC0RB_1RE0RD_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=110 d1a=11 *)
Lemma sbc7_891_12 : ~halts (TM_from_str "1RB---_1LC1RG_1LF1LD_0RE0LF_0LG0RF_1RE0LC_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RF1RD_0LE0RF_0RG0LF_1LE0RC_1RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=110 d1a=11 *)
Lemma sbc7_891_13 : ~halts (TM_from_str "1RB---_1LC1RG_1LF1LD_0RE0LF_1RB0RF_1RE0LC_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RF1RD_0LE0RF_1LB0LF_1LE0RC_1RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_891_14 : ~halts (TM_from_str "1RB---_1LC1RG_1LF1LD_1RE0LF_0LG0RD_1RE0LC_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RF1RD_1LE0RF_0RG0LD_1LE0RC_1RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.
