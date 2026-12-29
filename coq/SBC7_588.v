(* SBC7_588.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 588) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_588_00 : ~halts (TM_from_str "1RB---_1LC0LB_1RF0RD_0RF1LE_1RD0LB_1LE0RG_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_588_01 : ~halts (TM_from_str "1RB---_1LC0LB_1RF0RD_0RF1LE_1RE1LB_1LC0RG_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_588_02 : ~halts (TM_from_str "1RB---_1LC0LB_1RF1LD_0LE0LF_0RC0RC_1LG1RE_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LF1RD_0RE0RF_0LC0LC_1RG1LE_1RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_588_03 : ~halts (TM_from_str "1RB---_1LC0LB_1RF1LD_0LE1LA_1RF0LG_1RG1LG_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LF1RD_0RE1RA_1LF0RG_1LG1RG_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_588_04 : ~halts (TM_from_str "1RB---_1LC0LB_1RG0LD_1LE0LA_1LF1RB_1LB0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LG0RD_1RE0RA_1RF1LB_1RB0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_588_05 : ~halts (TM_from_str "1RB---_1LC0LB_1RG0LD_1LE1LA_1LF0RD_1LB0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LG0RD_1RE1RA_1RF0LD_1RB0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_588_06 : ~halts (TM_from_str "1RB---_1LC0LB_1RG0LD_1LE1LA_1LF1RB_1LB0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LG0RD_1RE1RA_1RF1LB_1RB0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_588_07 : ~halts (TM_from_str "1RB---_1LC0LC_0LA1LD_1LE0LB_0RE0RF_0RG1RF_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0RA1RD_1RE0RB_0LE0LF_0LG1LF_1RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_588_08 : ~halts (TM_from_str "1RB---_1LC0LC_0LD0RD_1RF1LE_0LF1LA_0RG0LC_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0RD0LD_1LF1RE_0RF1RA_0LG0RC_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_588_09 : ~halts (TM_from_str "1RB---_1LC0LC_0LD0RD_1RG1LE_0LF1LA_0RB1LF_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0RD0LD_1LG1RE_0RF1RA_0LB1RF_0LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=110010 d1a=- *)
Lemma sbc7_588_10 : ~halts (TM_from_str "1RB---_1LC0LC_0LD1LB_0RE0LA_1RF0RB_1RG0RF_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_588_11 : ~halts (TM_from_str "1RB---_1LC0LC_0LE0RD_1RC0RD_1LF0RB_1RC0LG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0RE0LD_1LC0LD_1RF0LB_1LC0RG_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_588_12 : ~halts (TM_from_str "1RB---_1LC0LC_0LE0RD_1RC0RD_1LF0RB_1RD0LG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0RE0LD_1LC0LD_1RF0LB_1LD0RG_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_588_13 : ~halts (TM_from_str "1RB---_1LC0LC_0LE0RD_1RF1LC_1RA1LG_1RB0LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0RE0LD_1LF1RC_1LA1RG_1LB0RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_588_14 : ~halts (TM_from_str "1RB---_1LC0LC_0LE0RD_1RF1LC_1RA1LG_1RB0LC_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0RE0LD_1LF1RC_1LA1RG_1LB0RC_0RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
