(* SBC7_6533.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6533) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_6533_00 : ~halts (TM_from_str "1RB0RG_0LC0RG_1RA0RD_0LE0RC_1LF1RE_1RD0LD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_6533_01 : ~halts (TM_from_str "1RB0RG_0LC0RG_1RA1LD_0LE0RC_1LF1RE_1RD0LD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_6533_02 : ~halts (TM_from_str "1RB0RG_0LC0RG_1RA1LD_1RE0LE_0LF0RC_1LD1RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6533_03 : ~halts (TM_from_str "1RB0RG_0LC0RG_1RD0RC_1LE0RG_1LA0LF_0LE---_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_1LD0LC_1RE0LG_1RA0RF_0RE---_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6533_04 : ~halts (TM_from_str "1RB0RG_0LC0RG_1RE1LD_0LE0RA_0RF0LG_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_1LE1RD_0RE0LA_0LF0RG_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_6533_05 : ~halts (TM_from_str "1RB0RG_0LC0RG_1RF0LD_1LE0RC_1LC0LB_1LC0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_1LF0RD_1RE0LC_1RC0RB_1RC0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_6533_06 : ~halts (TM_from_str "1RB0RG_0LC0RG_1RF0LD_1LE0RG_1LC0LB_1LC0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_1LF0RD_1RE0LG_1RC0RB_1RC0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6533_07 : ~halts (TM_from_str "1RB0RG_0LC0RG_1RF0RD_0LE---_1LB1RC_0RE0LA_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6533_08 : ~halts (TM_from_str "1RB0RG_0LC0RG_1RF0RD_0LE---_1LB1RC_0RE0LA_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_6533_09 : ~halts (TM_from_str "1RB0RG_0LC0RG_1RF1LD_1LE0RG_1LC0LB_1LC0RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_1LF1RD_1RE0LG_1RC0RB_1RC0LA_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_6533_10 : ~halts (TM_from_str "1RB0RG_0LC0RG_1RF1LD_1LE1LF_0RD0LB_1LC0RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_1LF1RD_1RE1RF_0LD0RB_1RC0LA_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6533_11 : ~halts (TM_from_str "1RB0RG_0LC0RG_1RG1LD_0LE0RA_1LF0LB_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_1LG1RD_0RE0LA_1RF0RB_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6533_12 : ~halts (TM_from_str "1RB0RG_0LC1LA_0RA1LD_0LE0LB_1LF---_1RA0RC_1RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6533_13 : ~halts (TM_from_str "1RB0RG_0LC1LA_0RA1LD_0LE0LG_1LF---_1RA0RC_1RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6533_14 : ~halts (TM_from_str "1RB0RG_0LC1LA_0RF0LD_0LE---_1RC1LB_1LD0RG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RA_0LF0RD_0RE---_1LC1RB_1RD0LG_0RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
