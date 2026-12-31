(* SBC7_12324.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12324) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_12324_00 : ~halts (TM_from_str "1RB1RG_0RC1RE_1RD0LB_1LE0RE_1RA0LF_0LE0LD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_12324_01 : ~halts (TM_from_str "1RB1RG_0RC1RE_1RD0LF_1LE0RE_1RA0LF_0LE0LD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111000 d1=111010 d1a=11101 *)
Lemma sbc7_12324_02 : ~halts (TM_from_str "1RB1RG_0RC1RE_1RD0RB_1LE1RA_---0LF_0LA1LG_0LF1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1;1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_12324_03 : ~halts (TM_from_str "1RB1RG_0RC1RE_1RD1RD_1LE0RE_1RA0LF_0LE0LD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_12324_04 : ~halts (TM_from_str "1RB1RG_0RC1RF_0LD---_1LE0LA_1LF1LC_0RA0LF_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_12324_05 : ~halts (TM_from_str "1RB1RG_0RC1RF_0LD---_1LE0RF_1LF1LC_0RA0LF_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_12324_06 : ~halts (TM_from_str "1RB1RG_0RC1RF_0LD0RG_1LE0LD_0LA1LF_0RB1RD_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_12324_07 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LB0LD_0LE0RA_1LA1LC_0RG0RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12324_08 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LC1LD_0LE0LF_1LA0LC_0RB0LG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LF_1RC1RD_0RE0RF_1RA0RC_0LB0RG_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12324_09 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD---_0RE0LA_0RA0LF_0LG0RD_1RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12324_10 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD---_1RE1LF_0RA0LB_0LD0RE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12324_11 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD---_1RE1LF_0RA0LB_0LD0RE_1LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_12324_12 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD0RA_0LE---_1LF1LE_0RC0LC_0LF0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_12324_13 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD0RA_1LE---_0LF1RB_1RA0LG_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_12324_14 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD0RA_1LE---_0LF1RE_1RA0LG_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.
