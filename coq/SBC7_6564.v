(* SBC7_6564.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6564) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6564_00 : ~halts (TM_from_str "1RB0RG_0RC0LC_0LD1RA_1RE0RB_1LF1LD_1RC0LE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6564_01 : ~halts (TM_from_str "1RB0RG_0RC0LC_0LD1RD_0LE---_0LF1LE_1RF1RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6564_02 : ~halts (TM_from_str "1RB0RG_0RC0LC_0RD0LE_1LE0LA_0LF1LF_0LA0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RC_0LD0RE_1RE0RA_0RF1RF_0RA0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6564_03 : ~halts (TM_from_str "1RB0RG_0RC0LC_0RD0LE_1LE0LA_0LF1LG_0LA0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RC_0LD0RE_1RE0RA_0RF1RG_0RA0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6564_04 : ~halts (TM_from_str "1RB0RG_0RC0LC_0RD0RB_1LE1RA_0LF1RF_0LA0LB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6564_05 : ~halts (TM_from_str "1RB0RG_0RC0LC_0RD1RE_1LA0RG_0RF---_1LD1RC_0RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_6564_06 : ~halts (TM_from_str "1RB0RG_0RC0LC_1LD0RA_1LE---_0LF0LB_1RB0LC_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RC_1RD0LA_1RE---_0RF0RB_1LB0RC_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_6564_07 : ~halts (TM_from_str "1RB0RG_0RC0LC_1LD0RE_0LE0LC_0LF0RD_1RG1LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_6564_08 : ~halts (TM_from_str "1RB0RG_0RC0LC_1LD1LF_0LE0LD_1RF1LC_0RA---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RC_1RD1RF_0RE0RD_1LF1RC_0LA---_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_6564_09 : ~halts (TM_from_str "1RB0RG_0RC0LC_1LD1RA_0LE0RF_1RA1LF_0LC0RA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6564_10 : ~halts (TM_from_str "1RB0RG_0RC0LC_1LD1RD_0LE---_0LF1LE_1RF1RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6564_11 : ~halts (TM_from_str "1RB0RG_0RC0LC_1LD1RE_0LE---_0RF1LF_0LA0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6564_12 : ~halts (TM_from_str "1RB0RG_0RC0LC_1LD1RF_0LE0RB_1RB1LD_0RD1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6564_13 : ~halts (TM_from_str "1RB0RG_0RC0LC_1RD0LB_1LE---_0LF1LE_1RF1RA_0LG0RF") c0.
Proof. solve_sbc7_vm 5000%N 1%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6564_14 : ~halts (TM_from_str "1RB0RG_0RC0LC_1RD1LE_0LB---_0LF1LE_1RF1RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
