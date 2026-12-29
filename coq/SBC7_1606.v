(* SBC7_1606.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1606) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1606_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA1LD_1RE1LD_1RF1RB_0RB0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1606_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA1RD_1RE1LD_1RF1RB_0RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1606_02 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA1RD_1RE1LD_1RF1RB_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1606_03 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA1RD_1RE1LD_1RF1RB_0RB0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_1606_04 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LC0LD_1LA0RF_1RD---_1RG0LD_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_1606_05 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LC0LD_1LA0RF_1RD---_1RG1RG_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1606_06 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LD0RA_1RE1RF_0RF1LG_1LC1RD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_1606_07 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LE0LD_0RA1LF_1RA0LF_1LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0RE0RD_0LA1RF_1LA0RF_1RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1606_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LE0LD_1LA---_1LD0RF_0RG1LG_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0RE0RD_1RA---_1RD0LF_0LG1RG_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1606_09 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LE0LD_1LA---_1LD1RF_0LG0RA_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0RE0RD_1RA---_1RD1LF_0RG0LA_0LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1606_10 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LE0LD_1LA---_1LD1RF_1LF0RG_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0RE0RD_1RA---_1RD1LF_1RF0LG_1LB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1606_11 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LE0LD_1LA---_1LD1RF_1LF0RG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0RE0RD_1RA---_1RD1LF_1RF0LG_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_1606_12 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LE0LD_1LA---_1LD1RF_1LG0RA_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0RE0RD_1RA---_1RD1LF_1RG0LA_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1606_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LE0LD_1LA---_1LD1RF_1LG0RG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0RE0RD_1RA---_1RD1LF_1RG0LG_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=0110 d1a=1 *)
Lemma sbc7_1606_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LE0LD_1LA---_1RF0LG_0RB0RF_1LC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
