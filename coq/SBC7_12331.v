(* SBC7_12331.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12331) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12331_00 : ~halts (TM_from_str "1RB1RG_1LC0LA_0RE0LD_1RE0LD_0LF0RA_1RA1LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12331_01 : ~halts (TM_from_str "1RB1RG_1LC0LA_1RD1LC_1RF1RE_1RD0RD_1RG0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_12331_02 : ~halts (TM_from_str "1RB1RG_1LC0LA_1RE1LD_0LB0LD_0RG0RF_0RA---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12331_03 : ~halts (TM_from_str "1RB1RG_1LC0LB_0LA1LD_1RE1LC_1RA0RF_---0LD_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_12331_04 : ~halts (TM_from_str "1RB1RG_1LC0LB_0LA1LD_1RE1LC_1RA1RF_---1RA_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_12331_05 : ~halts (TM_from_str "1RB1RG_1LC0LB_0LD1LB_1RE1RB_1RF1LF_1RA0RF_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12331_06 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LD0LC_1RE1LD_1RE1RF_1RA0RE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 1%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_12331_07 : ~halts (TM_from_str "1RB1RG_1LC0LB_1RD1LA_1RF0RE_0RD---_1LC0RG_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_12331_08 : ~halts (TM_from_str "1RB1RG_1LC0LB_1RE0LD_1LB1LF_1LB0RD_0RA---_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RB_1LE0RD_1RB1RF_1RB0LD_0LA---_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_12331_09 : ~halts (TM_from_str "1RB1RG_1LC0LB_1RE1LD_0LB0RC_1RF0RE_1RA1RD_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12331_10 : ~halts (TM_from_str "1RB1RG_1LC0LC_0LE0RD_1RA1LC_1RA1LF_0LA1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RC_0RE0LD_1LA1RC_1LA1RF_0RA1RA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_12331_11 : ~halts (TM_from_str "1RB1RG_1LC0LC_0RF1LD_1LE---_1LB0RG_0RA1LF_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_12331_12 : ~halts (TM_from_str "1RB1RG_1LC0LC_0RF1LD_1LE---_1LB0RG_0RA1RG_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_12331_13 : ~halts (TM_from_str "1RB1RG_1LC0LC_0RF1LD_1LE---_1LB0RG_0RF1RG_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_12331_14 : ~halts (TM_from_str "1RB1RG_1LC0LC_1LF1LD_1LE---_1LB0RG_1RG1LG_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.
