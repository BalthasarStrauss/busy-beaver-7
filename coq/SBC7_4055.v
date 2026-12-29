(* SBC7_4055.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4055) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4055_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RB0LD_1LC0LB_1RA0LD_0RB1RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4055_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RB0LD_1LC0LB_1RA0LD_0RG1RF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4055_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RB0LD_1LC0LB_1RA1RC_0RB1RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4055_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RB0LD_1LC0LB_1RA1RC_0RG1RF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4055_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RB0LD_1LC0LD_1RA0LB_0RB1RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4055_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RB0LD_1LC0LD_1RA0LB_0RG1RF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4055_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RB0LD_1LC0LD_1RA0LD_0RB1RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4055_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RB0LD_1LC0LD_1RA0LD_0RG1RF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4055_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RB0LD_1LC0LD_1RA1RC_0RB1RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4055_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RB0LD_1LC0LD_1RA1RC_0RG1RF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_4055_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RB1LD_1LA1LC_---1RF_1RG0LC_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LB1RD_1RA1RC_---1LF_1LG0RC_1LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_4055_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RC0LD_1LE1LC_1RA1RF_0RG1RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_4055_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RC0LD_1LE1LC_1RA1RF_1RB1RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_4055_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RC0LD_1LE1LC_1RA1RF_1RG1RE_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4055_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RD0LC_1LB0RA_0RD0LB_1LF0RG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
