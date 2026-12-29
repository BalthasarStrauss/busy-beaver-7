(* SBC7_2737.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2737) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2737_00 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA1RA_0RB0LE_0RF0RB_1RG---_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2737_01 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD1LA_1RE0LC_1LF0RD_0RG1RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RD1RA_1LE0RC_1RF0LD_0LG1LF_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2737_02 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD1LA_1RE0LC_1RF0RD_0RG1RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RD1RA_1LE0RC_1LF0LD_0LG1LF_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_2737_03 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD1LA_1RE0LC_1RG0RF_0RG---_1LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_2737_04 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD1LB_1LE1RF_1LA0LG_0LF0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RD1RB_1RE1LF_1RA0RG_0RF0LA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2737_05 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LE1LD_0LC0RF_1LA0RA_1RG---_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RE1RD_0RC0LF_1RA0LA_1LG---_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2737_06 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LF0LD_0RE0RG_1LF1RA_1RF1RE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2737_07 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LF1RB_0RE0LE_0RB0RF_0LG1RA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2737_08 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LG0RD_1LG1RE_0LE0RF_1RC---_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RG0LD_1RG1LE_0RE0LF_1LC---_1RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2737_09 : ~halts (TM_from_str "1RB0LD_1LC0RD_1RA1RD_0RF1LE_1RF1LC_0RG0RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2737_10 : ~halts (TM_from_str "1RB0LD_1LC0RD_1RA1RD_0RF1LE_1RF1LC_1RG0RA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_2737_11 : ~halts (TM_from_str "1RB0LD_1LC0RD_1RD1LC_0LE1RA_1RF0LG_0RG---_1LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_2737_12 : ~halts (TM_from_str "1RB0LD_1LC0RD_1RE0LD_0LC1LA_1RF0RA_0RG---_0RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D G F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2737_13 : ~halts (TM_from_str "1RB0LD_1LC0RD_1RE0LD_0RE0RF_0LB0RA_0RG---_0LE1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2737_14 : ~halts (TM_from_str "1RB0LD_1LC0RD_1RE0LD_0RE1RF_0LB0RA_1RG---_0LG1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
