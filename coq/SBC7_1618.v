(* SBC7_1618.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1618) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1618_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LF1LD_1LA1RG_1RB1LF_0LD0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RF1RD_1RA1LG_1LB1RF_0RD0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1618_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LF1LD_1LA1RG_1RB1LF_0LD0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RF1RD_1RA1LG_1LB1RF_0RD0LE_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1618_02 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LF1LD_1LA1RG_1RB1LF_0LD0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RF1RD_1RA1LG_1LB1RF_0RD0LE_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_1618_03 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LF1RD_0RE1RD_0RC0LD_0LG0LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RF1LD_0LE1LD_0LC0RD_0RG0RF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_1618_04 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LF1RD_0RE1RD_0RC0RC_0LG0LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RF1LD_0LE1LD_0LC0LC_0RG0RF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_1618_05 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LF1RD_0RE1RD_1LD0RC_0LG0LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RF1LD_0LE1LD_1RD0LC_0RG0RF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_1618_06 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LG0LD_0LE0LB_0RF0RD_1RA---_1RG1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_1618_07 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LG0LD_1LA1LF_1RA1LF_0RA0RG_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_1618_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LG0LD_1RA0LB_0RF0RD_1RA---_1RG1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_1618_09 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LG0LD_1RA0LB_1RF0RD_0LE---_1RG1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_1618_10 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LG0LD_1RA0LF_0RD0RD_1LC---_1RG1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_1618_11 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LG0LD_1RA1LF_0RD0RD_0RA---_1RG1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_1618_12 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LG0LD_1RA1RF_0RD0RD_0LA---_1RG1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1618_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LG1LD_1LA---_1RB0RF_1RB1LG_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RG1RD_1RA---_1LB0LF_1LB1RG_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1618_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LG1LD_1LA---_1RB0RF_1RB1LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RG1RD_1RA---_1LB0LF_1LB1RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
