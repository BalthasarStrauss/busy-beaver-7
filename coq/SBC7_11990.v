(* SBC7_11990.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11990) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_11990_00 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RD1LA_1RE0RC_1LC0RF_1RG0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11990_01 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RD1LB_0LG0RE_1LE1RF_---0RG_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11990_02 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RE0RD_0RE0LC_0LA0RG_1LB---_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11990_03 : ~halts (TM_from_str "1RB1RF_1LC0LC_0LD1RD_1RE1LB_0RA0LF_1LB0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;0;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11990_04 : ~halts (TM_from_str "1RB1RF_1LC0LC_0LD1RD_1RE1LB_0RA0LF_1LC0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;0;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11990_05 : ~halts (TM_from_str "1RB1RF_1LC0LC_0LD1RD_1RE1LB_0RA0LF_1RC0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;0;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_11990_06 : ~halts (TM_from_str "1RB1RF_1LC0LC_1LD1LB_1LE1LA_0RA0RG_---0RE_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RC_1RD1RB_1RE1RA_0LA0LG_---0LE_0RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11990_07 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RE1LD_1LC0LB_---0RA_0RD0RG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11990_08 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RE1LD_1LC0LD_---0RA_0RD0RG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11990_09 : ~halts (TM_from_str "1RB1RF_1LC0LD_0LB1RC_1RE1LD_1RA1LB_0RA0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11990_10 : ~halts (TM_from_str "1RB1RF_1LC0LD_0LG1LD_1LE0RC_1LF1LF_0LB0RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_0RG1RD_1RE0LC_1RF1RF_0RB0LA_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11990_11 : ~halts (TM_from_str "1RB1RF_1LC0LD_0LG1LD_1LE1RE_1LF1LF_0LB0RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_0RG1RD_1RE1LE_1RF1RF_0RB0LA_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11990_12 : ~halts (TM_from_str "1RB1RF_1LC0LD_0RA0LD_1LE0RF_0LB---_1RG0LD_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_11990_13 : ~halts (TM_from_str "1RB1RF_1LC0LD_0RB1LD_0LE0RG_1RF1LB_0RA0LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_0LB1RD_0RE0LG_1LF1RB_0LA0RC_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_11990_14 : ~halts (TM_from_str "1RB1RF_1LC0LD_0RD0LD_0LB1LE_1RA0RG_1RE---_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.
