(* SBC7_672.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 672) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_672_00 : ~halts (TM_from_str "1RB---_1LC0RE_1LE0LD_0LC0RF_0RF1LG_1RB1LF_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RE0RD_0RC0LF_0LF1RG_1LB1RF_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_672_01 : ~halts (TM_from_str "1RB---_1LC0RE_1LE0LD_0LC0RG_1LF0LG_0RD1RE_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RE0RD_0RC0LG_1RF0RG_0LD1LE_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_672_02 : ~halts (TM_from_str "1RB---_1LC0RE_1LE0LD_0LE0RE_1RF0LB_0RA0RG_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E A (@nil Sym) (@nil Sym) [0;0;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_672_03 : ~halts (TM_from_str "1RB---_1LC0RE_1LE0LD_0LE1LA_1RF0LB_1LE0RG_0RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RE0RD_0RE1RA_1LF0RB_1RE0LG_0LD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_672_04 : ~halts (TM_from_str "1RB---_1LC0RE_1LE0RD_1RF1RC_1LD0LC_0LE1RG_0LG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_672_05 : ~halts (TM_from_str "1RB---_1LC0RE_1LE1LD_0LC0RA_1LF0RF_0RG0LD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RE1RD_0RC0LA_1RF0LF_0LG0RD_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_672_06 : ~halts (TM_from_str "1RB---_1LC0RE_1LE1LD_0LC0RA_1LF0RF_0RG0LD_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RE1RD_0RC0LA_1RF0LF_0LG0RD_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_672_07 : ~halts (TM_from_str "1RB---_1LC0RE_1LE1LD_0LC0RA_1LF0RF_1RG0LD_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RE1RD_0RC0LA_1RF0LF_1LG0RD_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_672_08 : ~halts (TM_from_str "1RB---_1LC0RE_1LE1LD_1LE1LG_0RF0LF_1RA0RE_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RE1RD_1RE1RG_0LF0RF_1LA0LE_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B D G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_672_09 : ~halts (TM_from_str "1RB---_1LC0RE_1LE1RD_0RA0RE_1RF0LG_1RG1RA_1LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_672_10 : ~halts (TM_from_str "1RB---_1LC0RE_1LE1RD_0RA1LE_1RG0LF_1LE0LC_1RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_672_11 : ~halts (TM_from_str "1RB---_1LC0RE_1LF1LD_0RB0LC_1RF0RB_1RG1RD_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_672_12 : ~halts (TM_from_str "1RB---_1LC0RE_1LF1LD_0RB0LC_1RF1LE_1RG1RD_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_672_13 : ~halts (TM_from_str "1RB---_1LC0RE_1LF1LD_0RE0RF_1RG0LB_1RF1RB_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_672_14 : ~halts (TM_from_str "1RB---_1LC0RE_1LF1RD_0RG0LB_0LC1RD_1LD1LA_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RF1LD_0LG0RB_0RC1LD_1RD1RA_1RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
