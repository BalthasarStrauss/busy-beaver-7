(* SBC7_6220.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6220) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_6220_00 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LB0LD_0LE---_1RF1LC_0RA1RA_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_6220_01 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LB0LD_0LE---_1RF1LC_0RA1RA_0RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_6220_02 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LB0LD_0LE---_1RF1LC_0RA1RA_0RF1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_6220_03 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LB0LD_0LE---_1RF1LC_0RA1RA_1LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_6220_04 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LB0LD_0LE---_1RF1LC_0RA1RA_1LB1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_6220_05 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LB0LD_0LE---_1RF1LC_0RA1RA_1LF0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_6220_06 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LB0LD_0LE---_1RF1LC_0RA1RA_1LF0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_6220_07 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LB0LD_0LE---_1RF1LC_0RA1RA_1LF1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6220_08 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LB0LD_1LE---_1RA0LC_0RA1RF_1LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_6220_09 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LB0LD_1LE0RA_1RA0LC_1RA---_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_6220_10 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LB0LD_1LE0RC_1RA0LC_0RA---_1RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=101 d1a=- *)
Lemma sbc7_6220_11 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LB0RD_1LE0RG_0LE0LF_1LA0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [1;0;1] [0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6220_12 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD---_1LE0LD_0LF1LE_1RA1RG_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_6220_13 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LC_0LE0LE_0LF1LD_1RF1RA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D F B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_6220_14 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LC_0LE0LE_1RF1LB_1RA---_0RF0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.
