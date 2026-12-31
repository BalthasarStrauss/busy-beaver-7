(* SBC7_20241.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20241) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20241_00 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RD1LD_1RA0LF_0RC0LC_1LE0LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20241_01 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LD0LC_1RA0LC_0LF---_0LD0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20241_02 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LD0LC_1RA0LC_0LF---_0LD0RA_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20241_03 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LD0LC_1RA0LC_0LF---_0LD0RA_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20241_04 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RA_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LA_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20241_05 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RA_1LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LA_1RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20241_06 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RA_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LA_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20241_07 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RE_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LE_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20241_08 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RE_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LE_1LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20241_09 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LE0LD_0LC---_0LF0LA_1RE0RA_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1RE0RD_0RC---_0RF0RA_1LE0LA_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20241_10 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LE0LD_0RB---_1RF0LC_0RA0RA_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20241_11 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LE1LD_1LE---_1RF0LC_0RA0RA_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_20241_12 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LF0LD_0RE---_0LC0RA_1RE1LE_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1RF0RD_0LE---_0RC0LA_1LE1RE_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C F [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_20241_13 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LF0LD_0RE---_0LC0RA_1RG1LE_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1RF0RD_0LE---_0RC0LA_1LG1RE_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C F [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20241_14 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LF0LD_0RE0LB_1LC---_1RG0RC_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
