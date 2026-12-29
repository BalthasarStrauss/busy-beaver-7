(* SBC7_1573.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1573) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1573_00 : ~halts (TM_from_str "1RB0LB_1LA0LC_0RG1RD_0RE---_1RF1RA_0LE0RC_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1573_01 : ~halts (TM_from_str "1RB0LB_1LA0LC_0RG1RD_0RE---_1RF1RA_1LA0RC_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1573_02 : ~halts (TM_from_str "1RB0LB_1LA0LC_0RG1RD_0RE---_1RF1RA_1LA0RC_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1573_03 : ~halts (TM_from_str "1RB0LB_1LA0LC_0RG1RD_0RE---_1RF1RA_1LE0RC_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1573_04 : ~halts (TM_from_str "1RB0LB_1LA0LC_0RG1RD_0RE---_1RF1RA_1RB0RC_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1573_05 : ~halts (TM_from_str "1RB0LB_1LA0LC_0RG1RD_0RE---_1RF1RA_1RC0RC_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_1573_06 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LF0RD_1RE1LE_1RC0LA_0LA0LG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0RC_1RF0LD_1LE1RE_1LC0RA_0RA0RG_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_1573_07 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LF0RD_1RE1LE_1RC0LA_1LA0LG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0RC_1RF0LD_1LE1RE_1LC0RA_1RA0RG_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_1573_08 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LF0RD_1RE1LE_1RC0LA_1LA0LG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0RC_1RF0LD_1LE1RE_1LC0RA_1RA0RG_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_1573_09 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LF0RD_1RE1LE_1RC0LA_1LA1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0RC_1RF0LD_1LE1RE_1LC0RA_1RA1RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_1573_10 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LF0RD_1RE1LE_1RC0LA_1LA1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0RC_1RF0LD_1LE1RE_1LC0RA_1RA1RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_1573_11 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LF0RD_1RE1LE_1RC0LA_1RD0LG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0RC_1RF0LD_1LE1RE_1LC0RA_1LD0RG_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_1573_12 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LF0RD_1RE1LE_1RC0LG_1LA1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0RC_1RF0LD_1LE1RE_1LC0RG_1RA1RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1573_13 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LG0RD_1RE1RD_1RF---_1LA0RD_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0RC_1RG0LD_1LE1LD_1LF---_1RA0LD_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1573_14 : ~halts (TM_from_str "1RB0LB_1LA0LC_1RD0LC_1RE1LG_0RD0LF_0RA0RG_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.
