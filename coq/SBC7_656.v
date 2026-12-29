(* SBC7_656.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 656) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_656_00 : ~halts (TM_from_str "1RB---_1LC0RD_1RG0LD_1LE1RG_0LF0LB_1RD1RD_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1LG0RD_1RE1LG_0RF0RB_1LD1LD_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_656_01 : ~halts (TM_from_str "1RB---_1LC0RD_1RG0LD_1LE1RG_0LF0LB_1RE1RD_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1LG0RD_1RE1LG_0RF0RB_1LE1LD_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_656_02 : ~halts (TM_from_str "1RB---_1LC0RD_1RG0LD_1LE1RG_1LF0LB_0LB0LB_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1LG0RD_1RE1LG_1RF0RB_0RB0RB_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_656_03 : ~halts (TM_from_str "1RB---_1LC0RD_1RG0LD_1RE0LF_1RB0RA_1LC1RG_1LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_656_04 : ~halts (TM_from_str "1RB---_1LC0RD_1RG0LD_1RE0LF_1RB0RA_1LC1RG_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_656_05 : ~halts (TM_from_str "1RB---_1LC0RE_0LB0LD_1LA0RF_1LF1RG_0LF1LD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RB0RD_1RA0LF_1RF1LG_0RF1RD_1RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat G B C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_656_06 : ~halts (TM_from_str "1RB---_1LC0RE_0LB0LD_1LA1LA_1LF1RG_0LF1LD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RB0RD_1RA1RA_1RF1LG_0RF1RD_1RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat G B C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_656_07 : ~halts (TM_from_str "1RB---_1LC0RE_0LB1RD_0LE1LD_1LA1RF_1LC0RG_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;1;1;1] [1;1;1;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_656_08 : ~halts (TM_from_str "1RB---_1LC0RE_0LC0LD_1LA1LA_1LF1RE_0RB1LG_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RC0RD_1RA1RA_1RF1LE_0LB1RG_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_656_09 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LB_0RE1LD_1RF1RG_0RB1RF_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_656_10 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LD_1LE1LG_1RF0LG_0LF1RA_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RD0RD_1RE1RG_1LF0RG_0RF1LA_1RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_656_11 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LD_1LE1LG_1RF0LG_1RB1RA_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RD0RD_1RE1RG_1LF0RG_1LB1LA_1RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_656_12 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LD_1RE0LG_0RF0LA_0LB1RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_656_13 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LD_1RE0LG_0RF0LA_1LB1RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_656_14 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LD_1RE0LG_0RF0LG_1LB1RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
