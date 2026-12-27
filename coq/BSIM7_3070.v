(* BSIM7_3070.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3070) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=297860188105 ops=36726482 p=12 *)
Lemma bsim_3070_00 : halts (TM_from_str "1RB1LE_0LC0RE_1LA1RD_1LD0LC_1LF0RC_1RF1RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36726498). vm_cast_no_check (eq_refl (Some true)). Qed.
