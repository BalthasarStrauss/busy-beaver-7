(* SBC7_085.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 85) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_085_00 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0RC_1LB0RC_1LF0LG_1LG1LA_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1LD0LC_1RB0LC_1RF0RG_1RG1RA_0RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_085_01 : ~halts (TM_from_str "1RB---_1LC0LE_1RE0LD_1LB0LB_0LC1RF_0RG0RA_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1LE0RD_1RB0RB_0RC1LF_0LG0LA_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_085_02 : ~halts (TM_from_str "1RB---_1LC0LE_1RE1LD_0LB1LA_0LC0RF_0RG0RF_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1LE1RD_0RB1RA_0RC0LF_0LG0LF_1RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=01 d1=00 d1a=001 *)
Lemma sbc7_085_03 : ~halts (TM_from_str "1RB---_1LC0LE_1RF0LD_1LA0LE_1LF1LB_1RC0RG_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1LF0RD_1RA0RE_1RF1RB_1LC0LG_0RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [0;0] [1;1] [0;0;1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_085_04 : ~halts (TM_from_str "1RB---_1LC0LF_0LA0RD_0RE1RD_1LE1LB_1LB0LG_0RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0RA0LD_0LE1LD_1RE1RB_1RB0RG_0LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_085_05 : ~halts (TM_from_str "1RB---_1LC0LF_0RB0RD_0RE1RD_1LE1LB_1LG0LE_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LB0LD_0LE1LD_1RE1RB_1RG0RE_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_085_06 : ~halts (TM_from_str "1RB---_1LC0LF_0RG0LD_1LE0LA_1RB1LG_1RC0RF_1RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_085_07 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0RD_1LF1RC_0LA1LC_1RG1LB_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RE0LD_1RF1LC_0RA1RC_1LG1RB_1RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_085_08 : ~halts (TM_from_str "1RB---_1LC0LF_1LF1RD_1LE0LD_1LA0LB_1LD0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RF1LD_1RE0RD_1RA0RB_1RD0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_085_09 : ~halts (TM_from_str "1RB---_1LC0LF_1RE1LD_0LB0RC_0RG0RA_0LC0RC_1LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LE1RD_0RB0LC_0LG0LA_0RC0LC_1RF0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_085_10 : ~halts (TM_from_str "1RB---_1LC0LF_1RE1RD_0RA0RC_1LF1LF_0LG0RG_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_085_11 : ~halts (TM_from_str "1RB---_1LC0LF_1RF0LD_1RE1LG_1RB0RA_0RD1RF_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_085_12 : ~halts (TM_from_str "1RB---_1LC0LF_1RF1LD_1LE1LG_0LC0RG_0RD0LE_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LF1RD_1RE1RG_0RC0LG_0LD0RE_1LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_085_13 : ~halts (TM_from_str "1RB---_1LC0LF_1RF1RD_1RG1LE_0RB0LB_0LA0RD_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_085_14 : ~halts (TM_from_str "1RB---_1LC0LF_1RG1LD_1LE0RB_0RD0LG_0LB1RE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
