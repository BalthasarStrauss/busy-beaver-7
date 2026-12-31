(* SBC7_9492.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9492) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9492_00 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0RB0LC_0LD0LF_1LG---_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0RC_0RD0RF_1RG---_0LG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9492_01 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0RB0LC_0LD0LF_1LG---_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0RC_0RD0RF_1RG---_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9492_02 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0RB0LC_0LD0LF_1LG---_1RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0RC_0RD0RF_1RG---_1LG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9492_03 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0RB0LC_0LD0LF_1LG---_1RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0RC_0RD0RF_1RG---_1LG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9492_04 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0RB0LC_0LD0LF_1LG---_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0RC_0RD0RF_1RG---_1LG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9492_05 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0RB0LC_0LD0LF_1LG0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0RC_0RD0RF_1RG0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9492_06 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0RB0LC_0LD0LF_1LG0RC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0RC_0RD0RF_1RG0LC_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9492_07 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0RB0LC_0LD0LF_1LG0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0RC_0RD0RF_1RG0LD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9492_08 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0RB0LC_0LD0LF_1LG0RD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0RC_0RD0RF_1RG0LD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9492_09 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0RB0LC_0LD0LF_1LG1LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0RC_0RD0RF_1RG1RA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9492_10 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0RB0LC_0LD0LF_1LG1RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0RC_0RD0RF_1RG1LA_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9492_11 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0RB0LC_0LD0LF_1LG1RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0RC_0RD0RF_1RG1LB_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9492_12 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0RB0LC_0LD0LF_1RG---_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0RC_0RD0RF_1LG---_0RG0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9492_13 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0RB0LC_0LD0LF_1RG---_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0RC_0RD0RF_1LG---_0RG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9492_14 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0RB0LC_0LD0LF_1RG---_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0RC_0RD0RF_1LG---_1RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
