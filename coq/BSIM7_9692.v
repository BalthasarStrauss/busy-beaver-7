(* BSIM7_9692.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9692) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127997570161176 ops=34357294 p=12 *)
Lemma bsim_9692_00 : halts (TM_from_str "1RB0LD_0RC0RE_0LD0RB_1LE0LG_1LF0LE_0LA0LE_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34357310). vm_cast_no_check (eq_refl (Some true)). Qed.
