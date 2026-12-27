(* BSIM7_9443.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9443) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115096475398 ops=42454826 p=12 *)
Lemma bsim_9443_00 : halts (TM_from_str "1RB1LA_1RC0RC_1LD0RE_1LE0LA_0RD1LF_0RD0LG_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42454842). vm_cast_no_check (eq_refl (Some true)). Qed.
