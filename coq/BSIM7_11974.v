(* BSIM7_11974.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11974) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102283848411758 ops=25511739 p=12 *)
Lemma bsim_11974_00 : halts (TM_from_str "1RB1LG_0RC0LF_1RD0RE_1LE1RG_1RF0LD_0RA1RE_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25511755). vm_cast_no_check (eq_refl (Some true)). Qed.
