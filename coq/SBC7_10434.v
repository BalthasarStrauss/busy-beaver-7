(* SBC7_10434.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10434) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10434_00 : ~halts (TM_from_str "1RB1LG_1RC0RE_0RD0LA_0LE---_0RF1RB_1LB0RA_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10434_01 : ~halts (TM_from_str "1RB1LG_1RC0RE_0RD0LA_0LE---_0RF1RB_1LB1RF_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=25000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10434_02 : ~halts (TM_from_str "1RB1LG_1RC0RE_0RD0RB_0LE0LF_1RF---_1LA1RC_0LF0LF") c0.
Proof. solve_sbc7_vm 25000%N 4%nat F E B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 20000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10434_03 : ~halts (TM_from_str "1RB1LG_1RC0RE_0RD0RB_0LE0LF_1RF---_1LA1RC_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10434_04 : ~halts (TM_from_str "1RB1LG_1RC0RE_0RD0RB_0RE0LF_1RF---_1LA1RC_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10434_05 : ~halts (TM_from_str "1RB1LG_1RC0RE_0RD0RB_1RE0LF_1RF---_1LA1RC_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_10434_06 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LC1RD_1LA1LD_0RE0LF_0RA---_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LE_1RC1LD_1RA1RD_0LE0RF_0LA---_0RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=- *)
Lemma sbc7_10434_07 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD---_1LA0LD_0RF1RE_0LC1RB_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD---_1RA0RD_0LF1LE_0RC1LB_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10434_08 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0LB_0LA1RC_1RF---_0RC0LD_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD0RB_0RA1LC_1LF---_0LC0RD_0RF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10434_09 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0LE_0LA1RB_1RF0RB_1LF0LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10434_10 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0LE_0RA0LD_1RF0RB_1LF0LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10434_11 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0LE_0RA1RB_1RF0RB_1LF0LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10434_12 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0RA_0LF0RB_0RC0LE_1LB1LG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10434_13 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0RA_0LF1RE_0RC0LE_1LB0LG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10434_14 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0RA_1RB1RE_1RC1LF_---0LA_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
