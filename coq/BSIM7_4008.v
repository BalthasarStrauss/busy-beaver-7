(* BSIM7_4008.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4008) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36546538681785 ops=34647854 p=12 *)
Lemma bsim_4008_00 : halts (TM_from_str "1RB1RE_1LC0RA_0LF1LD_1LE0LC_1RA0RE_0LA0LG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34647870). vm_cast_no_check (eq_refl (Some true)). Qed.
