(* SBC7_5123.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5123) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5123_00 : ~halts (TM_from_str "1RB0RC_0LA1LG_1RD---_1LE0RA_1LB0LF_0LE1LF_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_1LD---_1RE0LA_1RB0RF_0RE1RF_1LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5123_01 : ~halts (TM_from_str "1RB0RC_0LA1LG_1RD---_1LE1LF_1LB0LD_0LE1RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_1LD---_1RE1RF_1RB0RD_0RE1LG_1LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_5123_02 : ~halts (TM_from_str "1RB0RC_0LA1LG_1RD0LA_1LE0RA_1LB0LF_0LE---_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_1LD0RA_1RE0LA_1RB0RF_0RE---_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_5123_03 : ~halts (TM_from_str "1RB0RC_0LA1LG_1RD0LD_1LE1RA_0LF0LE_1LB1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_1LD0RD_1RE1LA_0RF0RE_1RB1RC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;0;1;1;0;1] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_5123_04 : ~halts (TM_from_str "1RB0RC_0LA1LG_1RD0LE_1LE0RA_1LB0LF_1LE---_0LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_1LD0RE_1RE0LA_1RB0RF_1RE---_0RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=001111 d1a=001 *)
Lemma sbc7_5123_05 : ~halts (TM_from_str "1RB0RC_0LA1LG_1RD1RG_1LE1LC_1LB0LF_0LE---_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_1LD1LG_1RE1RC_1RB0RF_0RE---_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5123_06 : ~halts (TM_from_str "1RB0RC_0LA1RA_1LD0LE_1RE0LD_1RF1LC_0RE0RG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_5123_07 : ~halts (TM_from_str "1RB0RC_0LA1RA_1LD0RG_0LE1LF_1RC0LG_1LE---_0RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;1;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_5123_08 : ~halts (TM_from_str "1RB0RC_0LA1RA_1LD0RG_0LE1LF_1RC0LG_1LE---_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;1;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_5123_09 : ~halts (TM_from_str "1RB0RC_0LA1RA_1LD0RG_1RE1LF_0RB1LF_1LD0LD_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_5123_10 : ~halts (TM_from_str "1RB0RC_0LA1RA_1RD---_1RE0LE_0LF0RA_1LG1RF_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_5123_11 : ~halts (TM_from_str "1RB0RC_0LA1RA_1RD1RE_1LA1RB_1LF---_1LB0LG_1LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_5123_12 : ~halts (TM_from_str "1RB0RC_0LA1RA_1RD1RE_1LA1RB_1LF0RG_1LB0LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_5123_13 : ~halts (TM_from_str "1RB0RC_0LA1RA_1RD1RE_1LA1RG_1LF1LA_1LB0LE_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_5123_14 : ~halts (TM_from_str "1RB0RC_0LA1RA_1RD1RE_1LC0RG_1LF1LA_1LB0LE_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
