(* SBC7_923.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 923) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_923_00 : ~halts (TM_from_str "1RB---_1RC0LD_0RD0LF_1RE0LG_1LC1RA_0LB0RB_0RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_923_01 : ~halts (TM_from_str "1RB---_1RC0LD_0RD0LF_1RE0LG_1LC1RA_0LB0RB_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_923_02 : ~halts (TM_from_str "1RB---_1RC0LD_0RD0RC_0RE0LG_1LF1RA_0LG0RF_0LB1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_923_03 : ~halts (TM_from_str "1RB---_1RC0LD_0RD0RC_0RE0LG_1LF1RA_1LC0RF_0LB1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_923_04 : ~halts (TM_from_str "1RB---_1RC0LD_0RD0RF_0LE0RG_1LF0RC_1RD1LG_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001101 d1a=- *)
Lemma sbc7_923_05 : ~halts (TM_from_str "1RB---_1RC0LD_0RD1LE_1LE0RG_1LF0LB_0LB0LE_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_0LD1RE_1RE0LG_1RF0RB_0RB0RE_0LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_923_06 : ~halts (TM_from_str "1RB---_1RC0LD_0RD1LF_0RE0LB_1LB1RA_0RG1LG_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_923_07 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LB0LC_1RF1RA_1LB0RG_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_923_08 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LB0LC_1RF1RA_1LD0RG_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_923_09 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LB0LD_1RF1LA_1RC0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_923_10 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LB1LC_1RF1RC_0RA0RG_0RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_923_11 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LB1LC_1RF1RD_0RA0RG_0RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_923_12 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LB1LD_1RF1RC_0RA0RG_0RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_923_13 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LB1LD_1RF1RC_0RA0RG_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_923_14 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LB1LD_1RF1RD_0RA0RG_0RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
