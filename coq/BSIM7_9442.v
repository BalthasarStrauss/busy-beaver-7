(* BSIM7_9442.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9442) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86332682186 ops=42454826 p=12 *)
Lemma bsim_9442_00 : halts (TM_from_str "1RB1LA_1LC0RC_1LG0RD_0RG1LE_1RF0LF_---1RC_1LD0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42454842). vm_cast_no_check (eq_refl (Some true)). Qed.
