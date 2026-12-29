(* SBC7_5703.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5703) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5703_00 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LA---_1RE0LE_1LF1RF_0RA0LG_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5703_01 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LA---_1RE0LE_1LF1RF_0RA0LG_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5703_02 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LA0RA_0LF1LE_0LA---_1LG0RB_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5703_03 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LA0RG_1RE0LE_1LF1RF_0RA0LC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5703_04 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LA1LF_1RE0LE_1LF1RG_---0LC_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5703_05 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LA1LF_1RE0LE_1LF1RG_---0LC_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5703_06 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LA1LF_1RE0LE_1LF1RG_---0LC_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5703_07 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LA1LF_1RE0LE_1LF1RG_---0LC_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5703_08 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LA1LF_1RG0LE_1LF---_0RA0LC_1LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5703_09 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LA1LF_1RG1LE_1RF---_0RA0LC_1LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5703_10 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LA1LG_1RE1LE_1RF1RF_0RA0LC_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5703_11 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LA1RC_1RE0LE_1LF1RG_---0LC_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5703_12 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LA1RC_1RE0LE_1LF1RG_---0LC_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5703_13 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LA1RC_1RE0LE_1LF1RG_---0LC_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5703_14 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LA1RC_1RE0LE_1LF1RG_---0LC_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
